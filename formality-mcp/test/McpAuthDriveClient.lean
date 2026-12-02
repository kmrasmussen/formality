-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import McpHttpClient

/-!
# The MCP client of the live authorization drive

A deployment's end-to-end drive starts this against a running instance of the
authorization server (which hosts the protected MCP endpoint) and plays the
user: when this program prints `AUTHORIZE <url>`, the driver takes a signed-in
browser session through that URL and the consent screen, and writes back the
URL the authorization server redirected to.

Everything else is the ordinary client: the `401`, RFC 9728 and RFC 8414
discovery, PKCE S256, `resource`, the `iss` check, the token request — then
three tool calls whose outcomes are printed as `RESULT` lines for the driver to
judge. The user's answer to `send_message`'s confirmation is "send".

    mcp-auth-drive-client <mcp-url> <issuer> <authorization_details JSON> [--cimd <client-id-url>]
    mcp-auth-drive-client <mcp-url> <issuer> <authorization_details JSON> --refresh <margin-seconds>
    mcp-auth-drive-client --print-cimd <client-id-url>

With `--cimd` the client is NOT pre-registered: it presents the URL as its
`client_id` (draft-ietf-oauth-client-id-metadata-document-02), and the AS
fetches the document from there. `--print-cimd` prints that document — the
static file the e2e driver serves is this program's output, rendered from the
same `Config` the client authorizes with, so the file and the client cannot
disagree on the redirect URI or the name.

With `--refresh` the client asks for offline access (`Config.offline`) and
treats its access token as expired `margin` seconds early
(`Config.refreshMargin` — a client's own policy, not a test hook: any client
may renew early), so a drive against an authorization server with a
ten-minute token sees the refresh within seconds. Between its calls it prints
`PAUSE <label>` and waits for a line on stdin, so the drive can let the token
age and act on the authorization server in between (the drive's refresh
scenario). The refresh token never leaves
the client: the drive observes the authorization server's database, not the
client's secrets.
-/

open Mcp
open Rfc8259 (JsonValue)
open Rfc8259 (jsonText)

/-- A number, as the value it is. -/
def num (n : Nat) : JsonValue := Json.encode n

def driveMeta : RequestMeta :=
  { protocolVersion := protocolVersion
    clientCapabilities := ClientCapabilities.withElicitForm
    clientInfo := some { name := "formality-mcp-auth-drive", version := "0.1.0", title := none
                         description := none, websiteUrl := none }
    logLevel := none, progressToken := none }

/-- The user, answering the confirmation: send. -/
def user : Answerer := fun _ req => pure <| .ok <| match req with
  | .elicitForm _ _ => .obj [("action", .str "accept"), ("content", .obj [("send", .bool true)])]
  | _ => .obj [("action", .str "decline")]

def result (name : String) (r : Except ClientError JsonValue) : IO Unit := do
  match r with
  | .ok j => IO.println s!"RESULT {name} ok {jsonText j}"
  | .error e => IO.println s!"RESULT {name} err {e}"
  (← IO.getStdout).flush

def tool (c : Connection) (name : String) (args : JsonValue) : IO (Except ClientError JsonValue) :=
  c.callDriven .toolsCall [("name", .str name), ("arguments", args)] user 4

/-- The client's configuration. `cimd`: identify by metadata document instead of
the pre-registered `demo-agent`. -/
def driveConfig (issuer : String) (details : Option Rfc9396.Oauth.Details) (cimd : Option McpHttpClient.Auth.PublishedClientId) :
    McpHttpClient.Auth.Config :=
  { redirectUri := .ofLiteral "http://127.0.0.1/callback", clientName := "formality-mcp-auth-drive"
    kind := .native
    peerAddresses := .allowLoopback "the auth drive: the demo server and its authorization server are on loopback"
    preRegistered := if cimd.isSome then [] else [(issuer, .publicClient "demo-agent")]
    clientIdMetadataUrl := cimd
    userAgent := McpHttpClient.Auth.promptUser
    authorizationDetails := details
    log := fun s => IO.eprintln s!"auth: {s}" }

/-- Wait for the drive: print `PAUSE <label>`, read one line. -/
def pause (label : String) : IO Unit := do
  IO.println s!"PAUSE {label}"
  (← IO.getStdout).flush
  let _ ← (← IO.getStdin).getLine

/-- The refresh drive: three reads of the same listing, with the drive acting
between them. -/
def refreshRun (url : String) (cfg : McpHttpClient.Auth.Config) : IO UInt32 := do
  match ← McpHttpClient.connect url driveMeta (auth := some cfg) with
  | .error e => IO.println s!"RESULT connect err {e}"; return 1
  | .ok (c, _) =>
    IO.println "RESULT connect ok {}"
    let read := tool c "get_listing" (.obj [("listing", num 10)])
    result "first_read" (← read)
    pause "expire"
    result "after_expiry" (← read)
    pause "theft"
    result "after_theft" (← read)
    return 0

/-- **The edge**: the command line's JSON becomes typed entries
here, and an entry without `type` (RFC 9396 §2) is refused with the reason,
before anything is sent. -/
def readDetails (text : String) : Except String Rfc9396.Oauth.Details :=
  match Rfc9396.Oauth.Details.parseText text with
  | .ok d => .ok d
  | .error e => .error s!"not RFC 9396 authorization_details: {e.describe}"

def main (args : List String) : IO UInt32 := do
  if let [url, issuer, details, "--refresh", m] := args then
    let some margin := m.toNat? | IO.eprintln s!"not a number of seconds: {m}"; return 2
    let d ← match readDetails details with
      | .ok d => pure d | .error e => IO.eprintln e; return 2
    return ← refreshRun url
      { driveConfig issuer (some d) none with offline := true, refreshMargin := margin }
  if let ["--print-cimd", u] := args then
    let some cu := McpHttpClient.Auth.PublishedClientId.parse? u
      | IO.eprintln s!"not a client identifier URL (draft §3): {u}"; return 2
    IO.println ((driveConfig "" none (some cu)).metadataDocument cu.id).render
    return 0
  let (url, issuer, details, cimd) ← match args with
    | [url, issuer, details] => pure (url, issuer, details, none)
    | [url, issuer, details, "--cimd", u] =>
      match McpHttpClient.Auth.PublishedClientId.parse? u with
      | some cu => pure (url, issuer, details, some cu)
      | none => IO.eprintln s!"not a client identifier URL (draft §3): {u}"; return 2
    | _ => IO.eprintln "usage: mcp-auth-drive-client <mcp-url> <issuer> <authorization_details JSON> [--cimd <client-id-url>]"; return 2
  let d ← match readDetails details with
    | .ok d => pure d | .error e => IO.eprintln e; return 2
  let cfg := driveConfig issuer (some d) cimd
  match ← McpHttpClient.connect url driveMeta (auth := some cfg) with
  | .error e => IO.println s!"RESULT connect err {e}"; return 1
  | .ok (c, _) =>
    IO.println "RESULT connect ok {}"
    result "tools_list" (← c.call .toolsList [] |>.map (·.map fun _ => .null))
    result "get_listing" (← tool c "get_listing" (.obj [("listing", num 10)]))
    result "send_within" (← tool c "send_message" (.obj
      [("detail", num 0), ("listing", num 10), ("body", .str "Hello, is the room still available?")]))
    result "send_outside" (← tool c "send_message" (.obj
      [("detail", num 0), ("listing", num 11), ("body", .str "Hello from outside the grant")]))
    return 0
