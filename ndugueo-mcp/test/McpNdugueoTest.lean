-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Deriving -- shake: keep (the `Ndugueo.Reads`/`AnyRoute` vocabulary the guarded-route checks name)
public import Check
public import McpTestKit
public import McpNdugueo.Http
public import McpNdugueo.Program
public import McpCancelChecks
public import McpProgressChecks
public import McpLoggingChecks
public import McpProgramDriveChecks
public import CryptoOpenssl.HmacSha256.Openssl

public section
@[expose] section

/-!
# Runtime checks of the Ndugueo binding

The checks that name Ndugueo: the endpoint as a Ndugueo
program (`McpProgram.respond`, its clock an operation), the guarded route's
Origin screen through Ndugueo's own `prepare`, cancellation in process and over
a real socket (`McpCancelChecks`), progress end to end through formality-mcp's
own HTTP client (`McpProgressChecks`), and the guarded program route against
the native route, byte for byte (`McpProgramDriveChecks`). The server under test
is formality-mcp's `McpTestKit.testServer`, the one its own suite drives.

Exits non-zero on any failure, and on zero checks.
-/

open Mcp
open McpTestKit

/-- This executable is a native host: it derives keys on OpenSSL's HMAC. -/
instance : Crypto.HmacSha256.SecretBackend := Crypto.HmacSha256.SecretBackend.openssl
open Rfc8259 (JsonValue Decimal)
open Rfc8259 (jsonText)
open Ndugueo (AnyRoute RawRequest RequestContext Refusal StreamBudget)

/-! ## JSON literals, for the fixtures below (what `Lean.Json`'s coercions gave) -/

local instance : Coe String JsonValue := ⟨.str⟩
local instance : Coe Bool JsonValue := ⟨.bool⟩
local instance {n : Nat} : OfNat JsonValue n := ⟨.num (.ofNat n)⟩

/-- A tool whose handler is a Ndugueo PROGRAM: it reads the
clock as an operation, not as `IO`. -/
def clockTool : Tool (Ndugueo.Effect.Program [.clock]) :=
  { In := Args, returns := .content, name := ⟨"clock", by decide⟩, title := none
    description := none, annotations := none, objectInput := rfl
    handler := fun a _ => do
      let t ← Ndugueo.Effect.now
      pure (.complete (.ok [.text s!"n={a.n} at {t}"])) }

/-- A server of programs, with no seal: what a Worker can serve. -/
def programServer : Server (Ndugueo.Effect.Program [.clock]) :=
  { info := { name := "program", version := "0", title := none, description := none, websiteUrl := none }
    instructions := none
    discoverCache := { ttlMs := 0, cacheScope := .«private» }
    tools := some { tools := [clockTool], uniqueNames := by decide
                    listCache := { ttlMs := 0, cacheScope := .«private» } }
    resources := none, prompts := none, completions := none
    stateSeal := none, stateTtl := 0 }

/-- Run a program whose only operation is the clock, answering it with `t`
and counting the operations performed. -/
def clockOps (t : Nat) : (o : Ndugueo.Effect.Op) → IO o.Ret
  | .now => pure t
  | _ => throw (IO.userError "a clock-only program asked for another operation")

def runClock {α : Type} (t : Nat) (p : Ndugueo.Effect.Program [.clock] α) : IO (α × Nat) := do
  let n ← IO.mkRef 0
  let a ← p.interp fun o => do n.modify (· + 1); clockOps t o
  return (a, ← n.get)


/-- A guarded route's extra reads with the bearer credential REQUIRED: its
absence is refused by Ndugueo before the guard (a `401` with the challenge). -/
def requiredBearerExtra : Ndugueo.Reads :=
  [Ndugueo.Read.auth [.bearer]
    (.required (.uniform (.unauthorized (Ndugueo.challenge "Bearer" "mcp") .null)))]

def main : IO UInt32 := do
  let t ← IO.mkRef ({} : Tally)
  let key ← Crypto.Aead.Key.generate .chacha20Poly1305
  let s := testServer key
  let now := 1000

  /- ## The endpoint as a program (`McpProgram`) -/
  let preq (o : Http.Field) (body : String) : Http.HttpRequest :=
    { origin := o, protocolVersion := .value protocolVersion, mcpMethod := .value "tools/call"
      mcpName := .value "clock", body }
  let callClock := jsonText (JsonValue.obj [("jsonrpc", "2.0"), ("id", 41), ("method", "tools/call"),
    ("params", JsonValue.obj [("name", "clock"), ("arguments", JsonValue.obj [("n", 3)]),
      (MetaKey.field, metaJson (JsonValue.obj []))])])
  let (pr, pops) ← runClock 1234 (McpProgram.respond programServer rfl .loopback (preq .absent callClock))
  let pj : JsonValue := match pr.body with | .json j => j.val | _ => JsonValue.null
  check t "program endpoint: a tool call is answered application/json, the tool's clock read as an operation"
    (pr.status == 200 && (match pr.body with | .json _ => true | _ => false)
      && (jsonText pj).contains "n=3 at 1234") (jsonText pj)
  check t "program endpoint: the request performed exactly two operations (the endpoint's now, the tool's now)"
    (pops == 2) s!"{pops}"
  let (rr, rops) ← runClock 1234
    (McpProgram.respond programServer rfl .loopback (preq (.value "https://evil.example") callClock))
  check t "program endpoint: a refused Origin is 403 and performs no operation (respond_answer)"
    (rr.status == 403 && rops == 0) s!"{rr.status} {rops}"
  let (lr, _) ← runClock 1 (McpProgram.respond programServer rfl .loopback
    { origin := .absent, protocolVersion := .value protocolVersion, mcpMethod := .value "subscriptions/listen"
      mcpName := .absent
      body := jsonText (JsonValue.obj [("jsonrpc", "2.0"), ("id", 42), ("method", "subscriptions/listen"),
        ("params", JsonValue.obj [("notifications", JsonValue.obj []),
          (MetaKey.field, metaJson (JsonValue.obj []))])]) })
  check t "program endpoint: subscriptions/listen is a finite event stream, acknowledged then closed"
    (match lr.body with | .sse es => es.length == 2 | _ => false)

  /- ## Origin before authentication, on a GUARDED route

  Through Ndugueo's own `prepare` — the checks the dispatcher makes before any
  handler (`AnyRoute.run_factors`) — on a request built from header lines as
  the server captures them. The guards are stand-ins: `admitsAll` for a valid
  token, `refusesAll` for none. The theorem is
  `McpHttp.guardedRoute_origin_refused`; the live check, with a real token
  and introspection, is a driver over a running authorization server. -/
  let budget ← StreamBudget.new 1 .recommended
  let admitsAll : Unit → RequestContext (McpHttp.reads ++ McpHttp.protectedExtra) → Except Refusal Unit :=
    fun _ _ => .ok ()
  let refusesAll : Unit → RequestContext (McpHttp.reads ++ McpHttp.protectedExtra) → Except Refusal Unit :=
    fun _ _ => .error McpHttp.noTokenRefusal
  let guarded (g : Unit → RequestContext (McpHttp.reads ++ McpHttp.protectedExtra) → Except Refusal Unit) :
      AnyRoute Unit :=
    McpHttp.guardedRoute McpHttp.protectedExtra McpHttp.protectedReads_ok g (fun _ => s)
      (.exact ["https://desk.example"]) "/mcp" (fun _ => budget)
  let withO (o : String) : RawRequest :=
    { fieldLines := fun n => if n == McpHttp.originHeader then [o] else if n.value == "authorization" then ["Bearer valid"] else [] }
  let statusOf (r : AnyRoute Unit) (q : RawRequest) : Option UInt16 :=
    match r.prepare () q with
    | .error e => some e.status.toCode
    | .ok _ => none
  check t "guarded: a cross-origin request the guard ADMITS (a valid token) is 403"
    (statusOf (guarded admitsAll) (withO "http://evil.example") == some 403)
  check t "guarded: a cross-origin request the guard REFUSES (no token) is 403, not the guard's 401"
    (statusOf (guarded refusesAll) (withO "http://evil.example") == some 403)
  check t "guarded: a repeated Origin is 403 whatever the guard"
    (statusOf (guarded admitsAll) { fieldLines := fun n => if n == McpHttp.originHeader then ["https://desk.example", "https://desk.example"] else [] }
      == some 403)
  check t "guarded: the allowed Origin reaches the guard (admitted)"
    (statusOf (guarded admitsAll) (withO "https://desk.example") == none)
  check t "guarded: the allowed Origin reaches the guard (refused: its 401)"
    (statusOf (guarded refusesAll) (withO "https://desk.example") == some 401)
  check t "guarded: no Origin (a non-browser client) reaches the guard"
    (statusOf (guarded refusesAll) {} == some 401)
  check t "guarded: the 403 body is a JSON-RPC invalid-request error with no id"
    (match (guarded admitsAll).prepare () (withO "http://evil.example") with
     | .error e => e.body == encodeError none (.invalidRequest "Origin not allowed")
     | .ok _ => false)
  -- A guarded route whose credential is REQUIRED (Ndugueo answers its
  -- absence before the guard). Without the screen this route could
  -- not be built: `guardedRoute` would demand every extra read optional, since a
  -- required read is answered before the Origin. The Origin screen comes
  -- first (`Ndugueo.PipelineTheory.screenFirstSpec`).
  let guardedRequired : AnyRoute Unit :=
    McpHttp.guardedRoute (Env := Unit) (P := Unit) requiredBearerExtra (by decide) (fun _ _ => .ok ())
      (fun _ => s) (.exact ["https://desk.example"]) "/mcp" (fun _ => budget)
  let noToken (o : String) : RawRequest :=
    { fieldLines := fun n => if n == McpHttp.originHeader then [o] else [] }
  check t "guarded, credential REQUIRED: cross-origin with no token is 403, not the required read's 401"
    (statusOf guardedRequired (noToken "http://evil.example") == some 403)
  check t "guarded, credential REQUIRED: same-origin with no token is the required read's 401"
    (statusOf guardedRequired (noToken "https://desk.example") == some 401)

  /- ## Cancellation: the fixture, in process and over a socket -/
  McpCancelChecks.run (fun n ok d => check t n ok d)

  /- ## Progress, end to end, read by the real client -/
  McpProgressChecks.run (fun n ok d => check t n ok d)

  /- ## Logging, end to end, read by the real client -/
  McpLoggingChecks.run (fun n ok d => check t n ok d)

  /- ## The guarded program route against the native route -/
  ProgramDrive.run (fun n ok d => check t n ok d)

  let r := ← t.get
  IO.println s!"mcpndugueotest: {r.passed}/{r.passed + r.failed} checks passed"
  if r.passed + r.failed == 0 then
    IO.println "REFUSING: zero checks ran"
    return 1
  -- Reported to the CI gate as a typed `Check.Outcome`, once per process.
  let code ← Check.reportCounts "mcpndugueotest" r.passed r.failed
  -- Exit now, not when every task has finished: a cancellation defect leaves
  -- a handler's thread blocked forever, and the runtime would wait for it at
  -- the end of `main`. The checks above have already failed it (each wait has
  -- a patience); this keeps that a failure of the run, never a hung gate.
  (← IO.getStdout).flush
  IO.Process.exit code.toUInt8
