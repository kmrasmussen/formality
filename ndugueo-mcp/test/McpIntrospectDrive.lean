-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpProgramDriveChecks
public import HttpClient.Registration
public import CryptoOpenssl.HmacSha256.Openssl

public section
@[expose] section

/-!
# `mcp-introspect-drive` — the Worker's introspecting admission beside the native door

Serves, for each AS configuration it is handed, TWO guarded MCP endpoints on
loopback ports the caller leased:

* **native** — `McpHttp.handWrittenRouteAt` under `Oauth.ResourceServer.Admission.introspection`
  of the native client a configuration describes
  (`McpProgram.IntrospectionConfig.native`): the RS asks over formality-tls and
  verifies with OpenSSL (`Jose.verify`);
* **program** — `McpProgram.guardedRoute` under
  `McpProgram.introspectingAdmission` of the SAME configuration: the very
  program a Worker runs, its `http.fetch` answered by formality-http-client
  (`HttpClient.declaredRegistration`, loopback allowed — the differential's
  only) and its RS256 verdicts by OpenSSL (`Caps.crypto`,
  `Crypto.Prim.Openssl.interp`).

Both serve `ProgramDrive.fixture` (no seal). The configuration is **pinned
from files** — the AS's RFC 8414 metadata and its JWK Set, as a deployment's
`worker.json` pins them — so neither door fetches keys. The client secret is
read from `MCP_INTROSPECT_SECRET`, never from argv.

    MCP_INTROSPECT_SECRET=… mcp-introspect-drive ISSUER RESOURCE CLIENT_ID \
      LABEL:METADATA_FILE:JWKS_FILE:NATIVE_PORT:PROGRAM_PORT …

Prints `ready LABEL native=P program=Q` per configuration, then serves until
killed; a differential driver compares the two doors' answers.
-/

open Ndugueo Mcp Oauth Oauth.AccessToken Oauth.Introspection

/-- This executable is a native host: it derives keys on OpenSSL's HMAC. -/
instance : Crypto.HmacSha256.SecretBackend := Crypto.HmacSha256.SecretBackend.openssl

namespace IntrospectDrive

abbrev εi : Effect.Footprint := [.clock, .compute, .registered HttpClient.egressAny]

/-- The native host's declared primitives: `http.fetch`, by formality-http-client,
loopback admitted — this drive's AS and stub are on loopback. -/
def catalog : Effects.Catalog := ⟨[HttpClient.Declared.declaration], by decide⟩

def natives : Effects.Bound where
  catalog := catalog
  natives i := match i with
    | ⟨0, _⟩ => HttpClient.declaredRegistration
        (.allowLoopback "mcp-introspect-drive: its own AS and stub, on loopback")

def deployment : Deployment := .anyHost "a loopback differential"

def nativeApp (cfg : McpProgram.IntrospectionConfig) (e : Oauth.ResourceServer.Endpoint) (budget : StreamBudget) : App Unit :=
  let prot : McpHttp.Protection ProgramDrive.unitDecoder :=
    { expected := cfg.expected, admission := cfg.nativeAdmission ProgramDrive.unitDecoder, endpoint := e }
  { info := { title := "native-introspection", version := "0" }, env := (), deployment, staticDir := none
    routes := [McpHttp.handWrittenRouteAt "/mcp" (fun _ => prot) (fun _ _ => ProgramDrive.fixture) .loopback
      (fun _ => budget)]
    routesDistinct := by simp }

def programApp (cfg : McpProgram.IntrospectionConfig) (e : Oauth.ResourceServer.Endpoint) (root : Crypto.RootKey) :
    App Unit :=
  { info := { title := "program-introspection", version := "0" }, env := (), deployment, staticDir := none
    effects := fun _ => { Effect.Caps.none with crypto := Crypto.Prim.Openssl.interp root, natives }
    routes := [McpProgram.guardedRoute McpProgram.bearerExtra McpProgram.bearerReads_ok
      (McpProgram.introspectingAdmission (dec := ProgramDrive.unitDecoder) (ε := εi) (fun _ => cfg) (fun _ => e)
        (McpProgram.hostAsk (by decide)) (by decide) (by decide))
      (fun _ _ => ProgramDrive.fixture) (fun _ _ => rfl) .loopback "/mcp" (fun _ => McpHttp.replyAt e) (by decide)]
    routesDistinct := by simp }

def serveAt (app : App Unit) (port : UInt16) : IO Std.Http.Server := do
  let handler : Std.Http.Server.StatelessHandler :=
    { onRequest := Ndugueo.handle app .silent, onFailure := fun _ => pure () }
  Formality.blockOn (Std.Http.Server.serve (.v4 { addr := .ofParts 127 0 0 1, port }) handler)

def port? (s : String) : Option UInt16 :=
  s.toNat?.bind fun n => if h : n < 65536 then some (UInt16.ofNatLT n h) else none

def fail (msg : String) : IO UInt32 := do
  IO.eprintln s!"mcp-introspect-drive: {msg}"
  return 2

def run (args : List String) : IO UInt32 := do
  let issuer :: resource :: clientId :: confs := args
    | fail "usage: ISSUER RESOURCE CLIENT_ID LABEL:METADATA:JWKS:NATIVE_PORT:PROGRAM_PORT …"
  let some secret ← IO.getEnv "MCP_INTROSPECT_SECRET" | fail "MCP_INTROSPECT_SECRET is not set"
  let e ← match Oauth.ResourceServer.Endpoint.ofResource ∅ resource with
    | .ok e => pure e
    | .error w => return (← fail s!"resource {resource}: {w}")
  let .ok iss := Oauth.Issuer.parse issuer | fail s!"issuer {issuer}: not an issuer identifier"
  let expected : Expected := .ofRemote iss e.resource
  let root ← Crypto.RootKey.generate
  let budget ← StreamBudget.new 8 StreamPolicy.recommended
  let mut servers : Array Std.Http.Server := #[]
  for c in confs do
    let [label, mdFile, jwksFile, pn, pp] := c.splitOn ":"
      | return (← fail s!"not LABEL:METADATA:JWKS:NATIVE_PORT:PROGRAM_PORT: {c}")
    let (some pn, some pp) := (port? pn, port? pp) | return (← fail s!"{label}: ports")
    let md ← IO.FS.readFile mdFile
    let jwks ← IO.FS.readFile jwksFile
    let cfg ← match McpProgram.IntrospectionConfig.ofDocuments expected md jwks .jwtPath (ClientId.ofWire clientId)
        secret ⟨5, by decide⟩ ⟨5, by decide⟩ with
      | .ok cfg => pure cfg
      | .error err => return (← fail s!"{label}: {err.describe}")
    servers := servers.push (← serveAt (nativeApp cfg e budget) pn)
    servers := servers.push (← serveAt (programApp cfg e root) pp)
    IO.println s!"ready {label} native={pn} program={pp} endpoint={cfg.endpoint.url}"
    (← IO.getStdout).flush
  -- Serve until killed (the run script's cleanup trap).
  repeat IO.sleep 60000
  return 0

end IntrospectDrive

def main (args : List String) : IO UInt32 := IntrospectDrive.run args
