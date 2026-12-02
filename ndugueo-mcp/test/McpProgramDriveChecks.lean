-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Deriving -- shake: keep (`deriving Ndugueo.ApiType` runs its handler)
public import McpNdugueo.Http.Program
public import CryptoOpenssl.Prim.Openssl
public import NdugueoNative.Server
public import CryptoOpenssl.RsaSign
public import BlockOn
public import Rfc9110.MediaType
public import Std.Http.Server
public import CryptoOpenssl.HmacSha256.Openssl

public section
@[expose] section

/-!
# `McpProgramDriveChecks` — the program route against the native route, byte for byte

`McpHttp.handWrittenProgramRouteAt` is the program twin of
`McpHttp.handWrittenRouteAt`: the same reads, screen and guard (proved:
`handWrittenProgramRouteAt_prepare`), the same refusals and evidence from the
effectful stage (`nativeAdmission_refused`/`_admitted`), and after admission
the endpoint as a program (`McpProgram.answer_admitted`). What no theorem
reaches is the native route's handler, which runs in `ContextAsync` with a
task and a channel (`McpHttp.respondLive`). This drive serves the two routes
side by side, each in its own app on its own ephemeral loopback port, over
the same server (`fixture`, one definition at both monads, no seal), the same
key and the same token, and sends both the same corpus. Every response is
compared whole: status, every header but `Date`, body.

**KNOWN** — the one stated difference, counted separately and required to
hold: a request that asks for progress (`_meta.progressToken`) of a tool that
sends it is an event stream from the native route (live delivery) and JSON
from the program route (MCP Streamable HTTP, "Sending Messages" item 6: the
server MAY send notifications first; the client MUST support both). The
drive checks that the JSON-RPC response inside is the same.

Run by `mcptest` (so its suite re-checks it on every run) and by
`mcp-program-drive`, which prints every case. A check of `mcptest` fails
unless every comparison held, the KNOWN difference was seen, and at least one
request was sent.
-/

open Ndugueo Mcp Oauth Oauth.AccessToken Oauth.Introspection

/-- This executable is a native host: it derives keys on OpenSSL's HMAC. -/
instance : Crypto.HmacSha256.SecretBackend := Crypto.HmacSha256.SecretBackend.openssl

namespace ProgramDrive

/-! ## The fixture server, at any monad -/

structure AddArgs where
  a : Int
  b : Int
  deriving Ndugueo.ApiType

structure Sum where
  sum : Int
  deriving Ndugueo.ApiType

structure EchoArgs where
  text : String
  times : Option Nat
  deriving Ndugueo.ApiType

structure DeployArgs where
  environment : String
  deriving Ndugueo.ApiType

structure Confirm where
  confirm : Bool
  deriving Ndugueo.ApiType

def confirmQuestion : Question Confirm :=
  { key := "confirm_deploy", message := "Deploy now?", flat := by decide }

universe u
variable {m : Type → Type u} [Monad m]

def add : Tool m :=
  { In := AddArgs, returns := .structured Sum inferInstance
    name := ⟨"add", by decide⟩, title := some "Add two integers"
    description := some "Returns a + b as structured content."
    annotations := none, objectInput := rfl
    handler := fun args _ => pure (.complete (.ok (⟨args.a + args.b⟩ : Sum))) }

def echo : Tool m :=
  { In := EchoArgs, returns := .content
    name := ⟨"echo", by decide⟩, title := none
    description := some "Echo text, optionally repeated; reports progress when asked."
    annotations := none, objectInput := rfl
    handler := fun args call => do
      call.progress 1 (some 1) none
      let n := args.times.getD 1
      pure (.complete (.ok [.text (String.intercalate " " (List.replicate n args.text))])) }

/-- Parks state: on a server with no seal, `-32603` (`Mcp.Unsealed`). -/
def deploy : Tool m :=
  { In := DeployArgs, returns := .content
    name := ⟨"deploy", by decide⟩, title := none
    description := some "Asks before it deploys."
    annotations := none, objectInput := rfl
    handler := fun args _ =>
      pure (.inputRequired (.ask (.single confirmQuestion.key confirmQuestion.request)
        (some s!"ticket-for-{args.environment}"))) }

def fixture : Server m :=
  { info := { name := "mcp-program-drive", version := "0.1.0", title := none
              description := some "the guarded program route's differential fixture", websiteUrl := none }
    instructions := none
    discoverCache := { ttlMs := 0, cacheScope := .«private» }
    tools := some { tools := [add, echo, deploy], uniqueNames := by show ["add", "echo", "deploy"].Nodup; decide
                    listCache := { ttlMs := 0, cacheScope := .«private» } }
    completions := none, resources := none, prompts := none
    stateSeal := none
    stateTtl := 300 }

/-! ## The authorization server's key, and the protection -/

def iss : Oauth.Issuer := .ofLiteral "https://as.example"
def path : String := "/mcp"

/-- The AS's RFC 8414 document, publishing its keys at `/jwks`. -/
def asMetadata : AsMetadata := { sampleAsWithoutRar with jwksUri := some (.ofLiteral "https://as.example/jwks") }

def unitDecoder : DetailsDecoder Unit := fun _ => .ok ()

/-- An RS256 access token (RFC 9068) for `aud`, signed by `key`. -/
def mint (key : Crypto.SigningKey) (aud : String) (iat exp : Nat) (cnf : Option Jose.JwkThumbprint := none) :
    String :=
  let header := mintHeader "k"
  let claims : AccessClaims := ⟨iss, .ofNoColon "42" (by decide), [.ofWire aud], .ofOpaque "drive-cli", iat, exp, "j", 7, ∅, none, none, cnf⟩
  let enc (j : Jose.JsonValue) := Rfc4648.encodeString .base64urlUnpadded j.printD.toUTF8
  let si := enc header ++ "." ++ enc claims.toJson
  si ++ "." ++ Rfc4648.encodeString .base64urlUnpadded (Crypto.rs256Sign key si.toUTF8)

abbrev ε : Effect.Footprint := McpHttp.nativeFootprint

def deployment : Deployment := .anyHost "a loopback test server"

def nativeApp (prot : McpHttp.Protection unitDecoder) (budget : StreamBudget) : App Unit :=
  { info := { title := "native", version := "0" }, env := (), deployment, staticDir := none
    routes := [McpHttp.handWrittenRouteAt path (fun _ => prot) (fun _ _ => fixture) .loopback (fun _ => budget)]
    routesDistinct := by simp }

def programApp (prot : McpHttp.Protection unitDecoder) : App Unit :=
  { info := { title := "program", version := "0" }, env := (), deployment, staticDir := none
    routes := [McpHttp.handWrittenProgramRouteAt (ε := ε) path (fun _ => prot) (fun _ _ => fixture)
      (fun _ _ => rfl) .loopback (by decide) (by decide)]
    routesDistinct := by simp }

/-- The Worker route's footprint: the endpoint's clock and the crypto
operation (`compute`). -/
abbrev εw : Effect.Footprint := [.clock, .compute]

/-- **The Worker's admission, served natively**: the very
program a Worker runs — `McpProgram.verifyingAdmission` asking the host's
crypto operations (`McpProgram.hostAsk`, `Effect.Op.crypto`) — with the
native host's crypto capability (`Caps.crypto`, OpenSSL,
`Crypto.Prim.Openssl.interp`) answering them. -/
def workerApp (expected : Expected) (k : AsKeys expected.issuer) (e : Oauth.ResourceServer.Endpoint)
    (root : Crypto.RootKey) : App Unit :=
  { info := { title := "worker", version := "0" }, env := (), deployment, staticDir := none
    effects := fun _ => { Effect.Caps.none with crypto := Crypto.Prim.Openssl.interp root }
    routes := [McpProgram.guardedRoute McpProgram.bearerExtra McpProgram.bearerReads_ok
      (McpProgram.verifyingAdmission (dec := unitDecoder) (ε := εw) (fun _ => expected) (fun _ => k) (fun _ => e)
        (McpProgram.hostAsk (by decide)) (by decide))
      (fun _ _ => fixture) (fun _ _ => rfl) .loopback path (fun _ => McpHttp.replyAt e) (by decide)]
    routesDistinct := by simp }

/-! ## The corpus -/

def mcpHeaders (method : String) (name : Option String := none) : List (String × String) :=
  [("content-type", "application/json"), ("accept", "application/json, text/event-stream"),
   ("mcp-protocol-version", "2026-07-28"), ("mcp-method", method)]
    ++ (name.map fun n => [("mcp-name", n)]).getD []

def metaJ (extra : String := "") : String :=
  "\"_meta\":{\"io.modelcontextprotocol/protocolVersion\":\"2026-07-28\"," ++
  "\"io.modelcontextprotocol/clientCapabilities\":{}" ++ extra ++ "}"

def rpc (id : Nat) (method : String) (params : String) : String :=
  s!"\{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"{method}\",\"params\":\{{params}}}"

structure Case where
  name : String
  headers : List (String × String)
  body : String
  /-- The stated difference: native streams, program answers JSON. -/
  known : Bool := false

def corpus (good expired otherAud forged bound : String) : List Case :=
  let bearer (t : String) := [("authorization", s!"Bearer {t}")]
  let ok := bearer good
  [ { name := "no token", headers := mcpHeaders "tools/list", body := rpc 1 "tools/list" (metaJ) }
  , { name := "malformed authorization", headers := mcpHeaders "tools/list" ++ [("authorization", "Bearer")]
      body := rpc 1 "tools/list" (metaJ) }
  , { name := "expired token", headers := mcpHeaders "tools/list" ++ bearer expired, body := rpc 1 "tools/list" (metaJ) }
  , { name := "token signed by another key", headers := mcpHeaders "tools/list" ++ bearer forged
      body := rpc 1 "tools/list" (metaJ) }
  , { name := "DPoP-bound token presented as bearer", headers := mcpHeaders "tools/list" ++ bearer bound
      body := rpc 1 "tools/list" (metaJ) }
  , { name := "token for another resource", headers := mcpHeaders "tools/list" ++ bearer otherAud
      body := rpc 1 "tools/list" (metaJ) }
  , { name := "cross-origin, with a good token", headers := mcpHeaders "tools/list" ++ ok ++ [("origin", "http://evil.example")]
      body := rpc 1 "tools/list" (metaJ) }
  , { name := "loopback origin", headers := mcpHeaders "tools/list" ++ ok ++ [("origin", "http://127.0.0.1")]
      body := rpc 1 "tools/list" (metaJ) }
  , { name := "server/discover", headers := mcpHeaders "server/discover" ++ ok, body := rpc 2 "server/discover" (metaJ) }
  , { name := "tools/list", headers := mcpHeaders "tools/list" ++ ok, body := rpc 3 "tools/list" (metaJ) }
  , { name := "tools/call add", headers := mcpHeaders "tools/call" (some "add") ++ ok
      body := rpc 4 "tools/call" ("\"name\":\"add\",\"arguments\":{\"a\":2,\"b\":40}," ++ metaJ) }
  , { name := "tools/call echo, no progress asked", headers := mcpHeaders "tools/call" (some "echo") ++ ok
      body := rpc 5 "tools/call" ("\"name\":\"echo\",\"arguments\":{\"text\":\"hi\",\"times\":2}," ++ metaJ) }
  , { name := "tools/call echo, progress asked", headers := mcpHeaders "tools/call" (some "echo") ++ ok
      body := rpc 6 "tools/call" ("\"name\":\"echo\",\"arguments\":{\"text\":\"hi\"}," ++ metaJ ",\"progressToken\":\"p\"")
      known := true }
  , { name := "tools/call deploy, no elicitation capability", headers := mcpHeaders "tools/call" (some "deploy") ++ ok
      body := rpc 7 "tools/call" ("\"name\":\"deploy\",\"arguments\":{\"environment\":\"prod\"}," ++ metaJ) }
  , { name := "tools/call deploy (parks state, no seal)", headers := mcpHeaders "tools/call" (some "deploy") ++ ok
      body := rpc 15 "tools/call" ("\"name\":\"deploy\",\"arguments\":{\"environment\":\"prod\"}," ++
        "\"_meta\":{\"io.modelcontextprotocol/protocolVersion\":\"2026-07-28\"," ++
        "\"io.modelcontextprotocol/clientCapabilities\":{\"elicitation\":{\"form\":{}}}}") }
  , { name := "tools/call with unissued requestState", headers := mcpHeaders "tools/call" (some "add") ++ ok
      body := rpc 8 "tools/call" ("\"name\":\"add\",\"arguments\":{\"a\":1,\"b\":1},\"requestState\":\"forged\"," ++ metaJ) }
  , { name := "tools/call unknown tool", headers := mcpHeaders "tools/call" (some "nope") ++ ok
      body := rpc 9 "tools/call" ("\"name\":\"nope\",\"arguments\":{}," ++ metaJ) }
  , { name := "tools/call bad arguments", headers := mcpHeaders "tools/call" (some "add") ++ ok
      body := rpc 10 "tools/call" ("\"name\":\"add\",\"arguments\":{\"a\":\"x\"}," ++ metaJ) }
  , { name := "Mcp-Name mismatch", headers := mcpHeaders "tools/call" (some "echo") ++ ok
      body := rpc 11 "tools/call" ("\"name\":\"add\",\"arguments\":{\"a\":1,\"b\":1}," ++ metaJ) }
  , { name := "Mcp-Method missing", headers := (mcpHeaders "tools/list").filter (·.1 != "mcp-method") ++ ok
      body := rpc 12 "tools/list" (metaJ) }
  , { name := "not JSON", headers := mcpHeaders "tools/list" ++ ok, body := "{not json" }
  , { name := "unknown method", headers := mcpHeaders "frobnicate" ++ ok, body := rpc 13 "frobnicate" (metaJ) }
  , { name := "a notification", headers := mcpHeaders "notifications/cancelled" ++ ok
      body := "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/cancelled\",\"params\":{\"requestId\":1}}" }
  , { name := "handshake-era initialize", headers := (mcpHeaders "initialize").filter (·.1 != "mcp-protocol-version") ++ ok
      body := "{\"jsonrpc\":\"2.0\",\"id\":14,\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2025-06-18\",\"capabilities\":{},\"clientInfo\":{\"name\":\"d\",\"version\":\"0\"}}}" } ]

/-! ## The run -/

/-- The server's clock reading a 401 states about itself, `(now N)`
(`Jose.TimeError.toString`): it is the one thing in a response that is a
function of *when the server read its clock*, not of the request. -/
def nowStamp (body : String) : Option Nat :=
  match body.splitOn "(now " with
  | _ :: rest :: _ => (rest.takeWhile Char.isDigit).toString.toNat?
  | _ => none

/-- A response as compared: status, headers but `Date` (sorted), body with its
clock reading blanked (in the `WWW-Authenticate` challenge too, which repeats it). Two servers answering the same request a second apart
state different `now`s; that is not a difference between the routes. The
reading is not discarded: `stampWithin` checks it against the request's own
bracket of the test's clock.

A check like this one is flaky when it compares the reading: on the `expired
token` case the native server reads `(now T+500)` and the program
`(now T+501)` — the two servers each read the wall clock for their own
request, and a second boundary falls between the two posts. The tokens are
never the cause (every instant is an offset of one `now`, read once; the good
ones live a day, so no run's duration ages them).

TheoDD-comment-required: not provable — the server's clock is read inside the
route (`Crypto.unixNow`), a wall-clock FFI read, so no statement about two
requests' readings can be made. Made independent of elapsed time instead:
the comparison contains no reading, and the reading is bracketed
by the test's own clock. Checked by a 1.5 s pause planted between each pair
of requests (every pair then straddles a second boundary at least half the
time): the run passed. -/
def shape (r : Http.Response) : String :=
  let blank (t : String) := match nowStamp t with
    | some n => t.replace s!"(now {n})" "(now _)"
    | none => t
  let hs := (r.headers.toList.filter (·.1.toLower != "date")).map (fun (k, v) => s!"{k.toLower}: {blank v}")
  let body := blank r.body
  s!"{r.status}\n{"\n".intercalate (hs.toArray.qsort (· < ·)).toList}\n\n{body}"

/-- The reading a response states lies between the clock read before its
request was sent and after its reply came back (none stated: vacuously so). -/
def stampWithin (r : Http.Response) (lo hi : Nat) : Bool :=
  match nowStamp r.body with
  | some n => lo ≤ n && n ≤ hi
  | none => true

def post (port : UInt16) (c : Case) : IO (Except String Http.Response) := do
  match ← Http.requestVia (.plaintext "mcp-program-drive: its own servers, on loopback") "127.0.0.1" port
      .post path c.headers (some c.body.toUTF8) with
  | .error e => return .error s!"transport: {e}"
  | .ok r => return .ok r

/-- `post`, bracketed by the test's own clock readings. -/
def postTimed (port : UInt16) (c : Case) : IO (Except String Http.Response × Nat × Nat) := do
  let lo ← Crypto.unixNow
  let r ← post port c
  let hi ← Crypto.unixNow
  return (r, lo, hi)

/-- The JSON-RPC response of a reply: the body itself, or the `data:` line
of an event stream carrying an `"id"`. -/
def responseOf (r : Http.Response) : String :=
  if (r.header? "content-type").any Rfc9110.MediaType.eventStream.isNamedBy then
    let datas := (r.body.splitOn "\n").filterMap fun l =>
      if l.startsWith "data: " then some (l.drop 6).toString else none
    (datas.filter fun d => (d.splitOn "\"id\"").length > 1).getLast?.getD ""
  else r.body

def serveOn (app : App Unit) : IO (UInt16 × Std.Http.Server) := do
  let handler : Std.Http.Server.StatelessHandler :=
    { onRequest := Ndugueo.handle app .silent, onFailure := fun _ => pure () }
  let server ← Formality.blockOn (Std.Http.Server.serve (.v4 { addr := .ofParts 127 0 0 1, port := 0 }) handler)
  let some (.v4 addr) := server.localAddr | throw (IO.userError "no local IPv4 address")
  return (addr.port, server)

/-- What a run found. -/
structure Tally where
  same : Nat
  known : Nat
  differ : Nat

/-- The run held: no difference, the stated one seen, something compared. -/
def Tally.ok (t : Tally) : Bool := t.differ == 0 && t.known == 1 && t.same > 0

/-- The corpus, against the native route on `pn` and the program route on
`pp`, tokens minted by `key` for `resource`. -/
def compareAll (log : String → IO Unit) (key : Crypto.SigningKey) (resource : String) (pn pp : UInt16) :
    IO Tally := do
  let now ← Crypto.unixNow
  let good := mint key resource (now - 10) (now + 86400)
  let expired := mint key resource (now - 1000) (now - 500)
  let otherAud := mint key "http://127.0.0.1:1/elsewhere" (now - 10) (now + 86400)
  let .ok (_, otherKey, _) ← Crypto.generateSigningKey | throw (IO.userError "key generation failed")
  let forged := mint otherKey resource (now - 10) (now + 86400)
  let bound := mint key resource (now - 10) (now + 86400) (some ⟨"0ZcOCORZNYy-DWpqq30jZyJGHTN0d2HglBV3uiguA4I"⟩)
  let mut same := 0
  let mut differ := 0
  let mut known := 0
  for c in corpus good expired otherAud forged bound do
    let (n, nlo, nhi) ← postTimed pn c
    let (p, plo, phi) ← postTimed pp c
    match n, p with
    | .ok rn, .ok rp =>
      if !(stampWithin rn nlo nhi && stampWithin rp plo phi) then
        differ := differ + 1
        log s!"DIFFER {c.name}: a stated clock reading lies outside its request's window"
      else if c.known then
        let streamed := (rn.header? "content-type").any Rfc9110.MediaType.eventStream.isNamedBy
        let json := (rp.header? "content-type").any Rfc9110.MediaType.json.isNamedBy
        if streamed && json && responseOf rn == rp.body && rn.status == rp.status then
          known := known + 1
          log s!"KNOWN  {c.name}: native streams, program answers JSON; the response is the same"
        else
          differ := differ + 1
          log s!"DIFFER {c.name} (expected the stated difference)\n--- native\n{shape rn}\n--- program\n{shape rp}"
      else if shape rn == shape rp then
        same := same + 1
        log s!"SAME   {c.name}: {rn.status} {(rn.body.take 110).toString}"
      else
        differ := differ + 1
        log s!"DIFFER {c.name}\n--- native\n{shape rn}\n--- program\n{shape rp}"
    | n, p =>
      differ := differ + 1
      log s!"DIFFER {c.name}: transport {repr (n.toOption.map (·.status))} / {repr (p.toOption.map (·.status))}"
  return { same, known, differ }

/-- **Serve both routes, send the corpus to each, compare.** `log` is told
every case. -/
def drive (log : String → IO Unit) : IO (Tally × Tally) := do
  let .ok (_, key, pub) ← Crypto.generateSigningKey | throw (IO.userError "key generation failed")
  -- The resource identifier tokens name (RFC 8707). Checked as a value by
  -- both routes, never dialled.
  let resourceId : Oauth.ResourceIndicator := .ofLiteral "https://mcp.example/mcp"
  let resource := resourceId.toString
  let expected : Expected := .ofRemote iss resourceId
  let published : Jose.PublishedJwks := .mk [{ kid := "k", key := .rs256 pub }]
  let k ← match AsKeys.ofDocuments expected asMetadata.render published.toJson.printD with
    | .ok k => pure k
    | .error _ => throw (IO.userError "the AS's documents did not assemble")
  let endpoint ← match Oauth.ResourceServer.Endpoint.ofResource ∅ resource with
    | .ok e => pure e
    | .error w => throw (IO.userError s!"endpoint: {w}")
  let prot : McpHttp.Protection unitDecoder := { expected, admission := .localGrant k, endpoint }
  let budget ← StreamBudget.new 8 StreamPolicy.recommended
  let (pn, sn) ← serveOn (nativeApp prot budget)
  let (pp, sp) ← serveOn (programApp prot)
  let (pw, sw) ← serveOn (workerApp expected k endpoint (← Crypto.RootKey.generate))
  try
    log "== the program route under the native admission"
    let tp ← compareAll log key resource pn pp
    log "== the program route under the Worker's admission (verifyingAdmission)"
    let tw ← compareAll log key resource pn pw
    pure (tp, tw)
  finally
    Formality.blockOn sn.shutdown
    Formality.blockOn sp.shutdown
    Formality.blockOn sw.shutdown

/-- For `mcptest`. -/
def run (check : String → Bool → String → IO Unit) : IO Unit := do
  let lines ← IO.mkRef (#[] : Array String)
  let (tp, tw) ← drive fun l => lines.modify (·.push l)
  let differs := "\n".intercalate ((← lines.get).toList.filter (·.startsWith "DIFFER"))
  check s!"program route ≡ native route, byte for byte ({tp.same} same, {tp.known} KNOWN, {tp.differ} differ)"
    tp.ok differs
  check s!"Worker admission ≡ native local grant, byte for byte ({tw.same} same, {tw.known} KNOWN, {tw.differ} differ)"
    tw.ok differs

end ProgramDrive
