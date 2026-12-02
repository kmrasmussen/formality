-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Check
public import McpTestKit
public import Mcp.Http
public import Mcp.Stdio
public import Mcp.StdioLegacy
public import McpToolSurface
public import McpAuthorityChecks
public import McpClientSchemaChecks
public import CryptoOpenssl.HmacSha256.Openssl
public import Crypto.RootKey.InProcess -- `RootKey.generate`, for the legacy-token check (it came through Ndugueo before)

public section
@[expose] section

/-!
# Runtime checks — what the theorems cannot reach

Three kinds of fact live here rather than in `Mcp.Theory`:

1. **Below the FFI wall.** The production `requestState` seal is HMAC-SHA256
   via OpenSSL; its behaviour (round trip, tamper, wrong binding, expiry) is
   observable, not provable.
2. **End to end through the real stdio line handler**, with the real seal, on
   the exact bytes a client would send.
3. **Findings about dependencies**, pinned so that a fix upstream is noticed
   (the check then fails and must be updated deliberately).

The protocol core's suite: nothing here names a web framework. The checks of
the Ndugueo binding — the endpoint as a program, the guarded route's Origin
screen, cancellation over a socket, the program route against the native one —
are ndugueo-mcp's `mcpndugueotest`.

Exits non-zero on any failure, and on zero checks.
-/

open Mcp
open McpTestKit

/-- This executable is a native host: it derives keys on OpenSSL's HMAC. -/
instance : Crypto.HmacSha256.SecretBackend := Crypto.HmacSha256.SecretBackend.openssl
open Rfc8259 (JsonValue Decimal)
open Rfc8259 (jsonText)

/-- A fixture JSON value as a wire message. A fixture that does not fit the
message budget is a test bug; it surfaces as the `null` message rather than a
partial `get!`. -/
def msg (j : JsonValue) : Message :=
  match message? j with
  | .ok m => m
  | .error _ => ⟨.null, by simp [JsonValue.depth]⟩

/-! ## JSON literals, for the fixtures below (what `Lean.Json`'s coercions gave) -/

local instance : Coe String JsonValue := ⟨.str⟩
local instance : Coe Bool JsonValue := ⟨.bool⟩
local instance {n : Nat} : OfNat JsonValue n := ⟨.num (.ofNat n)⟩

def main : IO UInt32 := do
  let t ← IO.mkRef ({} : Tally)
  let key ← Crypto.Aead.Key.generate .chacha20Poly1305
  let s := testServer key
  let now := 1000

  /- ## The production seal, directly (AEAD: ChaCha20-Poly1305) -/
  let sl := aeadSeal key
  let b := stateBinding "tools/call" "stepper" (JsonValue.obj [("n", 1)])
  let n1 ← Crypto.Aead.Nonce.fresh
  let tok := sl.mint n1 b 2000 "secret-ish"
  check t "aead seal: round trip" ((sl.verify b now tok).toOption == some "secret-ish")
  check t "aead seal: expired is refused" ((sl.verify b 2000 tok).toOption == none)
  let b' := stateBinding "tools/call" "stepper" (JsonValue.obj [("n", 2)])
  check t "aead seal: different arguments are refused" (match sl.verify b' now tok with
    | .error .wrongBinding => true | _ => false)
  let flipped := String.ofList (tok.toList.set 3 (if tok.toList[3]! == 'A' then 'B' else 'A'))
  check t "aead seal: a flipped character is refused" ((sl.verify b now flipped).toOption == none)
  let other := aeadSeal (← Crypto.Aead.Key.generate .chacha20Poly1305)
  check t "aead seal: another key is refused" ((other.verify b now tok).toOption == none)
  -- Confidentiality: neither the state nor the binding appears in the token's bytes.
  let raw := (Rfc4648.decode .base64 tok).getD .empty
  let contains (hay needle : ByteArray) : Bool :=
    (List.range (hay.size + 1 - needle.size)).any fun i => hay.extract i (i + needle.size) == needle
  check t "aead seal: the token decodes to nonce ‖ ciphertext ‖ tag"
    (raw.size == 12 + 16 + 16 + b.toUTF8.size + "secret-ish".toUTF8.size)
  check t "aead seal: the state is not readable in the token" (!contains raw "secret-ish".toUTF8)
  check t "aead seal: the arguments are not readable in the token" (!contains raw b.toUTF8)
  -- The token carries the fresh nonce it was handed (the property freshNonceSpec states).
  check t "aead seal: the token's nonce is the fresh nonce" (raw.extract 0 12 == n1.bytes)
  let tok2 := sl.mint (← Crypto.Aead.Nonce.fresh) b 2000 "secret-ish"
  check t "aead seal: the same state sealed twice gives different tokens" (tok != tok2)
  -- Every single-bit flip of the token's bytes is refused.
  let mut flipsAccepted := 0
  for i in [0:raw.size] do
    for j in [0:8] do
      let bad := Rfc4648.encodeString .base64 (raw.set! i (raw.get! i ^^^ ((1 : UInt8) <<< j.toUInt8)))
      if (sl.verify b now bad).isOk then flipsAccepted := flipsAccepted + 1
  check t s!"aead seal: all {raw.size * 8} single-bit flips of the token are refused" (flipsAccepted == 0)
  check t "aead seal: every truncation is refused"
    ((List.range raw.size).all fun k =>
      !(sl.verify b now (Rfc4648.encodeString .base64 (raw.extract 0 k))).isOk)
  -- AES-256-GCM, through the same construction.
  let slg := aeadSeal (← Crypto.Aead.Key.generate .aes256Gcm)
  let tokg := slg.mint (← Crypto.Aead.Nonce.fresh) b 2000 "gcm state"
  check t "aead seal (AES-256-GCM): round trip" ((slg.verify b now tokg).toOption == some "gcm state")
  check t "aead seal (AES-256-GCM): a ChaCha token is refused" ((slg.verify b now tok).toOption == none)
  -- An HMAC-era token (the previous format) is refused, not misparsed.
  let legacy := Crypto.signToken ((← Crypto.RootKey.generate).derive ⟨"formality-mcp/legacy-state-test/v1"⟩)
    "{\"b\":\"x\",\"s\":\"y\"}" 2000
  check t "aead seal: a legacy HMAC token is refused" ((sl.verify b now legacy).toOption == none)

  /- ## The same, end to end through the line handler -/
  let r1 := one (← Stdio.handleLine s now noEmit (callLine 1 (JsonValue.obj [("n", 7)]) []))
  let st := (result r1 >>= fun r => getAs? String r "requestState")
  check t "round 1: input_required with sealed state"
    ((result r1 >>= fun r => getAs? String r "resultType") == some "input_required"
      && st.isSome) (jsonText r1)
  let answer := JsonValue.obj [("ok", JsonValue.obj [("action", "accept"), ("content", JsonValue.obj [("ok", true)])])]
  match st with
  | none => check t "round 2 (skipped: no state)" false
  | some st => do
    let r2 := one (← Stdio.handleLine s now noEmit (callLine 2 (JsonValue.obj [("n", 7)])
      [("inputResponses", answer), ("requestState", JsonValue.str st)]))
    check t "round 2: completes with the state round 1 parked"
      ((result r2 >>= fun r => r.lookup "content").map jsonText
        == some "[{\"type\":\"text\",\"text\":\"state=n=7\"}]") (jsonText r2)
    -- The same state, presented with DIFFERENT arguments: refused.
    let r3 := one (← Stdio.handleLine s now noEmit (callLine 3 (JsonValue.obj [("n", 8)])
      [("inputResponses", answer), ("requestState", JsonValue.str st)]))
    check t "state replayed against other arguments: -32602" (errCode r3 == some (-32602)) (jsonText r3)
    -- Tampered.
    let bad := String.ofList (st.toList.set 5 (if st.toList[5]! == 'x' then 'y' else 'x'))
    let r4 := one (← Stdio.handleLine s now noEmit (callLine 4 (JsonValue.obj [("n", 7)])
      [("inputResponses", answer), ("requestState", JsonValue.str bad)]))
    check t "tampered state: -32602" (errCode r4 == some (-32602)) (jsonText r4)
    -- Expired: same state, presented after its TTL.
    let r5 := one (← Stdio.handleLine s (now + 61) noEmit (callLine 5 (JsonValue.obj [("n", 7)])
      [("inputResponses", answer), ("requestState", JsonValue.str st)]))
    check t "expired state: -32602" (errCode r5 == some (-32602)) (jsonText r5)

  -- An elicitation answer whose content fails the derived schema.
  let r6 := one (← Stdio.handleLine s now noEmit (callLine 6 (JsonValue.obj [("n", 1)])
    [("inputResponses", JsonValue.obj [("ok", JsonValue.obj [("action", "accept"),
      ("content", JsonValue.obj [("ok", "yes")])])])]))
  check t "elicitation content failing its schema is not accepted"
    ((result r6 >>= fun r => getAs? Bool r "isError") == some true) (jsonText r6)

  -- Without the elicitation capability: -32021 naming it.
  let noCapsLine := jsonText (JsonValue.obj [("jsonrpc", "2.0"), ("id", 7), ("method", "tools/call"),
    ("params", JsonValue.obj [("name", "stepper"), ("arguments", JsonValue.obj [("n", 1)]),
      (MetaKey.field, metaJson (JsonValue.obj []))])])
  let r7 := one (← Stdio.handleLine s now noEmit noCapsLine)
  check t "no elicitation capability: -32021 with requiredCapabilities"
    (errCode r7 == some (-32021) &&
      ((r7.lookup "error" >>= (·.lookup "data") >>= (·.lookup "requiredCapabilities")
        >>= (·.lookup "elicitation")).isSome)) (jsonText r7)

  /- ## A server with no seal (`Mcp.Unsealed`) -/
  let u : Server IO := { s with stateSeal := none }
  let ru1 := one (← Stdio.handleLine u now noEmit (callLine 31 (JsonValue.obj [("n", 7)]) []))
  check t "no seal: a handler that parks state is answered -32603, the state never sent"
    (errCode ru1 == some (-32603) && (result ru1).isNone) (jsonText ru1)
  let ru2 := one (← Stdio.handleLine u now noEmit
    (callLine 32 (JsonValue.obj [("n", 7)]) [("requestState", JsonValue.str "anything")]))
  check t "no seal: any requestState is refused -32602 (this server issued none)"
    (errCode ru2 == some (-32602) &&
      (((ru2.lookup "error").bind (getAs? String · "message")) == some s!"Invalid params: {StateError.unissued.describe}"))
    (jsonText ru2)
  let ru3 := one (← Stdio.handleLine u now noEmit (match st with
    | some tok => callLine 33 (JsonValue.obj [("n", 7)]) [("requestState", JsonValue.str tok)]
    | none => ""))
  check t "no seal: a token the SEALED server minted is refused too"
    (errCode ru3 == some (-32602)) (jsonText ru3)

  /- ## Wire-level rules -/
  let lst := jsonText (JsonValue.obj [("jsonrpc", "2.0"), ("id", "L"), ("method", "subscriptions/listen"),
    ("params", JsonValue.obj [("notifications", JsonValue.obj [("toolsListChanged", true)]),
      (MetaKey.field, metaJson (JsonValue.obj []))])])
  let ls ← Stdio.handleLine s now noEmit lst
  check t "subscriptions/listen: ack first, then a result carrying subscriptionId"
    (ls.length == 2 &&
     getAs? String ls[0]! "method" == some "notifications/subscriptions/acknowledged" &&
     ((ls[1]!.lookup "result" >>= (·.lookup "_meta") >>= (getAs? String · MetaKey.subscriptionId))
       == some "L")) (toString (ls.map (jsonText ∘ (·.val))))

  let resp := one (← Stdio.handleLine s now noEmit
    "{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{}}")
  check t "a JSON-RPC response from the client is not answered" (resp == JsonValue.null)
  let notif ← Stdio.handleLine s now noEmit
    "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/cancelled\",\"params\":{\"requestId\":1}}"
  check t "a notification gets no response" notif.isEmpty
  -- Repeated member names: refused at the protocol layer, where
  -- `Lean.Json`'s parse had kept the last of each before anything could look.
  let dupEnvelope := one (← Stdio.handleLine s now noEmit
    "{\"jsonrpc\":\"2.0\",\"id\":1,\"id\":2,\"method\":\"tools/list\",\"params\":{}}")
  check t "repeated names: an envelope naming `id` twice is -32600, answered with no id"
    (errCode dupEnvelope == some (-32600) && dupEnvelope.lookup "id" == none) (jsonText dupEnvelope)
  let dupParams := one (← Stdio.handleLine s now noEmit (callLine 31 (JsonValue.obj [("n", 1), ("n", 2)]) []))
  check t "repeated names: arguments naming a member twice are -32602, with the request's id"
    (errCode dupParams == some (-32602) && dupParams.lookup "id" == some (Json.encode (31 : Nat)))
    (jsonText dupParams)
  let dupMeta := one (← Stdio.handleLine s now noEmit (callLine 32 (JsonValue.obj [("n", 1)])
    [(MetaKey.field, metaJson formCaps)]))
  check t "repeated names: a second `_meta` is -32602 (not the last one read)"
    (errCode dupMeta == some (-32602)) (jsonText dupMeta)
  let deep := String.join (List.replicate 600 "[") ++ String.join (List.replicate 600 "]")
  let rd := one (← Stdio.handleLine s now noEmit deep)
  check t "600-deep nesting: parse error, not a crash" (errCode rd == some (-32700)) (jsonText rd)

  /- ## Framing on hostile strings: no line break, and the text reads back.
     `frame_no_eol` and `frame_parse` prove both for the printer's specification;
     this observes the code that runs (formality-rfc8259's `@[csimp]` fast printer). -/
  for str in ["a\nb", "\r\n", "  ", "tab\there", "\x00\x01\x1f", "quote\"back\\slash",
              "émoji 🎉", String.ofList (List.replicate 50 '\n')] do
    let j := JsonValue.obj [("text", JsonValue.str str)]
    let line := frame (msg j)
    let ok := !line.toList.contains '\n' && !line.toList.contains '\r' &&
      (match JsonValue.parse line with | .ok j' => j' == j | .error _ => false)
    check t s!"frame escapes {repr str} and round-trips" ok

  /- ## Streamable HTTP: the spec's Value Encoding table, decoded -/
  for (wire, expect) in [("us-west1", some "us-west1"),
      ("=?base64?SGVsbG8sIOS4lueVjA==?=", some "Hello, 世界"),
      ("=?base64?IHBhZGRlZCA=?=", some " padded "),
      ("=?base64?bGluZTEKbGluZTI=?=", some "line1\nline2"),
      ("=?base64?PT9iYXNlNjQ/bGl0ZXJhbD89?=", some "=?base64?literal?="),
      (" padded ", none),            -- leading/trailing space must be encoded
      ("=?base64?not base64?=", none)] do
    check t s!"Mcp-Name value {repr wire}" (Http.decodeValue wire == expect)
      s!"{repr (Http.decodeValue wire)}"

  -- The client's encoder round-trips through the server's decoder, on the
  -- strings the conformance suite uses and a few more.
  for v in ["us-west1", "", "Hello, 世界", " padded ", "line1\nline2", "line1\r\nline2",
            "\tindented", "us west 1", "=?base64?literal?=", "😀", "a\x00b"] do
    check t s!"encodeValue round trip {repr v}" (Http.decodeValue (Http.encodeValue v) == some v)
      s!"{repr (Http.encodeValue v)}"

  /- ## x-mcp-header validation (client side) -/
  let prop (ty : String) (h : JsonValue) : JsonValue := JsonValue.obj [("type", JsonValue.str ty), ("x-mcp-header", h)]
  let schema (props : List (String × JsonValue)) : JsonValue :=
    JsonValue.obj [("type", "object"), ("properties", JsonValue.obj props)]
  let ok (j : JsonValue) : Bool := (Http.headerParams j).toOption.isSome
  check t "x-mcp-header: string/integer/boolean accepted"
    (ok (schema [("a", prop "string" "A"), ("b", prop "integer" "B"), ("c", prop "boolean" "C")]))
  check t "x-mcp-header: number refused" (!ok (schema [("a", prop "number" "A")]))
  check t "x-mcp-header: object refused" (!ok (schema [("a", prop "object" "A")]))
  check t "x-mcp-header: empty refused" (!ok (schema [("a", prop "string" "")]))
  check t "x-mcp-header: space refused" (!ok (schema [("a", prop "string" "A B")]))
  check t "x-mcp-header: colon refused" (!ok (schema [("a", prop "string" "A:B")]))
  check t "x-mcp-header: case-insensitive duplicate refused"
    (!ok (schema [("a", prop "string" "Region"), ("b", prop "string" "region")]))
  check t "x-mcp-header: inside items (not statically reachable) refused"
    (!ok (schema [("a", JsonValue.obj [("type", "array"), ("items", prop "string" "A")])]))
  check t "x-mcp-header: nested through properties is reachable"
    (ok (schema [("o", JsonValue.obj [("type", "object"), ("properties", JsonValue.obj [("x", prop "string" "X")])])]))
  let ps := (Http.headerParams (schema [("r", prop "string" "Region"), ("p", prop "integer" "Priority"),
    ("v", prop "boolean" "Verbose")])).toOption.getD []
  let args := JsonValue.obj [("r", "us-west1"), ("p", 42), ("v", JsonValue.null)]
  check t "Mcp-Param headers: values mirrored, null omitted"
    (match Http.paramHeaders args ps with
     | .ok hs => hs.length == 2 && hs.contains ("Mcp-Param-Region", "us-west1") && hs.contains ("Mcp-Param-Priority", "42")
     | .error _ => false)
    s!"{repr (Http.paramHeaders args ps |>.toOption)}"
  -- http§schema-extension: a mirrored integer is within ±(2^53−1) (the protocol's
  -- integer rule).
  let withP (n : Decimal) : JsonValue := JsonValue.obj [("r", "eu"), ("p", JsonValue.num n)]
  let pri := ps.filter (·.header == "Priority")
  check t "Mcp-Param headers: 2^53-1 mirrored"
    ((Http.paramHeaders (withP ⟨2 ^ 53 - 1, 0⟩) pri).toOption == some [("Mcp-Param-Priority", "9007199254740991")])
  check t "Mcp-Param headers: -(2^53-1) mirrored"
    ((Http.paramHeaders (withP ⟨-(2 ^ 53 - 1), 0⟩) pri).toOption == some [("Mcp-Param-Priority", "-9007199254740991")])
  check t "Mcp-Param headers: 2^53 refused, not mirrored"
    ((Http.paramHeaders (withP ⟨2 ^ 53, 0⟩) pri).toOption.isNone)
  check t "Mcp-Param headers: -2^53 refused, not mirrored"
    ((Http.paramHeaders (withP ⟨-(2 ^ 53), 0⟩) pri).toOption.isNone)
  check t "Mcp-Param headers: 42.0 is the integer 42"
    ((Http.paramHeaders (withP ⟨420, 1⟩) pri).toOption == some [("Mcp-Param-Priority", "42")])
  check t "Mcp-Param headers: 4.2 refused (not an integer), not silently omitted"
    ((Http.paramHeaders (withP ⟨42, 1⟩) pri).toOption.isNone)
  check t "Mcp-Param headers: an object value refused, not silently omitted"
    ((Http.paramHeaders (JsonValue.obj [("p", JsonValue.obj [])]) pri).toOption.isNone)

  /- ## SSE (client side) -/
  check t "parseSse: two events, a comment, CRLF"
    (Http.parseSse "event: message\r\ndata: {\"a\":1}\r\n\r\n: keep-alive\n\nevent: message\ndata: {\"b\":2}\n\n"
      == ["{\"a\":1}", "{\"b\":2}"])
  -- The renderer is formality-event-stream's encoder since 2026-11-15, and
  -- its bytes are the hand-written renderer's, pinned here.
  check t "renderSse: one event: message per framed message, bytes unchanged"
    (Http.renderSse [msg JsonValue.null, msg (JsonValue.obj [("a", JsonValue.bool true)])]
      == "event: message\ndata: null\n\nevent: message\ndata: {\"a\":true}\n\n")
  check t "renderSse then parseSse: the framed messages, in order"
    (Http.parseSse (Http.renderSse [msg JsonValue.null, msg (JsonValue.str "x\r\ny")])
      == ["null", "\"x\\r\\ny\""])

  /- ## The handshake-era front (`Mcp.Legacy`) -/
  let lo : Legacy.Options := { experimental := [("claude/channel", JsonValue.obj [])] }
  let inc (line : String) : Incoming := match JsonValue.Bounded.parse line with
    | .ok m => decodeIncoming m
    | .error _ => .invalid none (.parse "bad")
  let req (id : Nat) (m : String) (params : Option JsonValue) : String :=
    jsonText (JsonValue.obj ([("jsonrpc", JsonValue.str "2.0"), ("id", Json.encode id), ("method", JsonValue.str m)]
      ++ (match params with | some p => [("params", p)] | none => [])))
  let (p0, a0) := Legacy.step s lo .fresh (inc (req 1 "server/discover" (some (JsonValue.obj [(MetaKey.field, metaJson formCaps)]))))
  check t "legacy: server/discover is -32601, so a dual-era client uses the handshake"
    (match a0 with | .answer [j] => errCode j == some (-32601) | _ => false)
  let (_, a1) := Legacy.step s lo p0 (inc (req 2 "tools/list" none))
  check t "legacy: a request before initialize is refused, not dispatched"
    (match a1 with | .answer [j] => errCode j == some (-32600) | _ => false)
  let initP (v : String) : JsonValue := JsonValue.obj [("protocolVersion", JsonValue.str v),
    ("capabilities", JsonValue.obj []), ("clientInfo", JsonValue.obj [("name", "t"), ("version", "1")])]
  let (p1, a2) := Legacy.step s lo .fresh (inc (req 3 "initialize" (some (initP "2025-06-18"))))
  let initRes := match a2 with | .answer [j] => result j | _ => none
  check t "legacy: initialize answers the client's version when spoken"
    ((initRes.bind (getAs? String · "protocolVersion")) == some "2025-06-18")
  check t "legacy: initialize advertises the derived tools capability and the operator's experimental ones"
    (match initRes.bind (·.lookup "capabilities") with
     | some c => (c.lookup "tools").isSome &&
         ((c.lookup "experimental").bind (·.lookup "claude/channel")).isSome
     | none => false)
  let (_, a3) := Legacy.step s lo .fresh (inc (req 4 "initialize" (some (initP "1999-01-01"))))
  check t "legacy: an unknown version is answered with this front's newest"
    (match a3 with
     | .answer [j] => ((result j).bind (getAs? String · "protocolVersion")) == some "2025-11-25"
     | _ => false)
  let (p2, a4) := Legacy.step s lo p1 (inc "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}")
  check t "legacy: notifications/initialized is the moment pushes may start"
    (match a4 with | .ready => true | _ => false)
  let (_, a5) := Legacy.step s lo p2 (inc (req 5 "tools/list" none))
  match a5 with
  | .dispatch r =>
    let rep ← serve s now (← s.drawFresh) noEmit r
    let j := one (encodeReply s.info rep)
    check t "legacy: tools/list without params is lifted onto serve and answered"
      (((result j).bind (·.lookup "tools")).isSome)
  | _ => check t "legacy: tools/list without params is lifted onto serve and answered" false
  let (_, a6) := Legacy.step s lo p2 (inc (req 6 "tools/call" (some (JsonValue.obj
    [("name", "stepper"), ("arguments", JsonValue.obj [("n", 1)])]))))
  match a6 with
  | .dispatch r =>
    let rep ← serve s now (← s.drawFresh) noEmit r
    let j := one (encodeReply s.info rep)
    check t "legacy: a tool asking for input is -32021, never an input_required the old era cannot read"
      (errCode j == some (-32021)) (jsonText j)
  | _ => check t "legacy: a tool asking for input is -32021, never an input_required the old era cannot read" false
  let lifted := Legacy.liftParams none (some (JsonValue.obj [("name", "x"),
    (MetaKey.field, JsonValue.obj [("progressToken", Json.encode (7 : Nat))])]))
  check t "legacy: the lifted _meta decodes, carrying the progress token and no capabilities"
    (match RequestMeta.decode (some lifted) with
     | .ok m => m.progressToken.map (·.val) == some (Json.encode (7 : Nat)) && m.protocolVersion == protocolVersion
         && m.clientCapabilities == ClientCapabilities.none
     | .error _ => false)
  check t "legacy: the lifted params keep every other member"
    (getAs? String lifted "name" == some "x")
  -- The stdio loop's line handler, writing into a buffer: one message per line.
  let buf ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let w : StdioLegacy.Writer := { lock := ← Std.Mutex.new true, out := IO.FS.Stream.ofBuffer buf }
  let (q1, r1) ← StdioLegacy.handleLine s { options := lo } w .fresh (req 7 "initialize" (some (initP "2025-11-25")))
  let (_, r2) ← StdioLegacy.handleLine s { options := lo } w q1 "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}"
  let out := String.fromUTF8! (← buf.get).data
  check t "legacy stdio: initialize writes one line; initialized writes none and reports ready"
    ((out.splitOn "\n").length == 2 && !r1 && r2) out
  w.close
  w.write (msg (JsonValue.obj [("late", true)]))
  check t "legacy stdio: after the connection closes, a push writes nothing"
    (String.fromUTF8! (← buf.get).data == out)

  /- ## Both eras over Streamable HTTP (`Mcp.Http.eraOf`, 2026-11-07) -/
  let hreq (pv mm mn : Http.Field) (body : String) : Http.HttpRequest :=
    { origin := .absent, protocolVersion := pv, mcpMethod := mm, mcpName := mn, body }
  let post (h : Http.HttpRequest) : IO Http.HttpResponse := do
    Http.handle s .loopback now (← s.drawFresh) noEmit h
  let bodyJ (r : Http.HttpResponse) : JsonValue := match r.body with
    | .json j => j.val | .sse es => (es.getLastD default).val | .empty => JsonValue.null
  let i1 ← post (hreq .absent .absent .absent (req 101 "initialize" (some (initP "2025-06-18"))))
  check t "http legacy: initialize (no header) is answered 200 with the asked revision"
    (i1.status == 200 && ((result (bodyJ i1)).bind (getAs? String · "protocolVersion"))
      == some "2025-06-18") (jsonText (bodyJ i1))
  check t "http legacy: initialize over HTTP advertises tools and NO experimental push capability"
    (match (result (bodyJ i1)).bind (·.lookup "capabilities") with
     | some c => (c.lookup "tools").isSome && (c.lookup "experimental").isNone
     | none => false)
  let i2 ← post (hreq .absent .absent .absent (req 102 "initialize" (some (initP "2024-11-05"))))
  check t "http legacy: an unspoken revision is negotiated to this front's newest"
    (((result (bodyJ i2)).bind (getAs? String · "protocolVersion")) == some "2025-11-25")
  let n1 ← post (hreq (.value "2025-06-18") .absent .absent "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}")
  check t "http legacy: notifications/initialized is 202, no body" (n1.status == 202)
  let l1 ← post (hreq (.value "2025-06-18") .absent .absent (req 103 "tools/list" (some (JsonValue.obj []))))
  check t "http legacy: tools/list at 2025-06-18 is served by the one dispatcher"
    (l1.status == 200 && ((result (bodyJ l1)).bind (·.lookup "tools")).isSome) (jsonText (bodyJ l1))
  let l2 ← post (hreq .absent .absent .absent (req 104 "tools/list" none))
  check t "http legacy: no header and no _meta is read as 2025-03-26 and served"
    (l2.status == 200 && ((result (bodyJ l2)).bind (·.lookup "tools")).isSome) (jsonText (bodyJ l2))
  let pg ← post (hreq (.value "2025-11-25") .absent .absent (req 105 "ping" none))
  check t "http legacy: ping is answered {}" (pg.status == 200 && result (bodyJ pg) == some (JsonValue.obj []))
  let pl ← post (hreq (.value "2025-06-18") .absent .absent (req 106 "prompts/list" none))
  check t "http legacy: an unserved method is -32601 with HTTP 200 (old clients read only 2xx bodies)"
    (pl.status == 200 && errCode (bodyJ pl) == some (-32601)) s!"{pl.status} {(jsonText (bodyJ pl))}"
  let c1 ← post (hreq (.value "2025-06-18") .absent .absent (req 107 "tools/call" (some (JsonValue.obj
    [("name", "stepper"), ("arguments", JsonValue.obj [("n", 1)])]))))
  check t "http legacy: tools/call reaches the tool (asking for input → -32021, readable by old clients)"
    (c1.status == 200 && errCode (bodyJ c1) == some (-32021)) s!"{c1.status} {(jsonText (bodyJ c1))}"
  let c2 ← post (hreq (.value "2025-06-18") .absent (.value "not-stepper") (req 108 "tools/call" (some (JsonValue.obj
    [("name", "stepper"), ("arguments", JsonValue.obj [("n", 1)])]))))
  check t "http legacy: a PRESENT Mcp-Name that disagrees with the body is still 400 -32020"
    (c2.status == 400 && errCode (bodyJ c2) == some (-32020)) s!"{c2.status} {(jsonText (bodyJ c2))}"
  let m1 ← post (hreq .absent .absent .absent (req 109 "tools/list" (some (JsonValue.obj [(MetaKey.field, metaJson formCaps)]))))
  check t "http modern: a 2026-07-28 body without the header is still 400 -32020 (no fall into the old era)"
    (m1.status == 400 && errCode (bodyJ m1) == some (-32020)) s!"{m1.status} {(jsonText (bodyJ m1))}"
  let m2 ← post (hreq (.value protocolVersion) (.value "initialize") .absent (req 110 "initialize" (some (initP "2025-06-18"))))
  check t "http modern: initialize under the 2026-07-28 header is still -32601/404"
    (m2.status == 404 && errCode (bodyJ m2) == some (-32601)) s!"{m2.status} {(jsonText (bodyJ m2))}"
  let m3 ← post (hreq (.value protocolVersion) (.value "tools/list") .absent
    (req 111 "tools/list" (some (JsonValue.obj [(MetaKey.field, metaJson formCaps)]))))
  check t "http modern: a 2026-07-28 tools/list is served as before"
    (m3.status == 200 && ((result (bodyJ m3)).bind (·.lookup "tools")).isSome) (jsonText (bodyJ m3))
  let o1 ← post { hreq .absent .absent .absent (req 112 "initialize" (some (initP "2025-06-18"))) with
    origin := .value "http://evil.example" }
  check t "http legacy: Origin is checked before the era — a rebinding page's initialize is 403"
    (o1.status == 403)

  /- ## Findings about dependencies, pinned -/
  -- json-schema's `HasJSONSchema Nat` was `{type: integer}` with no
  -- `minimum: 0`, so a `Nat` field's published schema admitted -1 that the
  -- decoder refused. CLOSED 2026-10-14 by `Ndugueo.natSchema`, now formality-json-schema's `HasSchema Nat` (priority-high
  -- override, `minimum: 0`; found independently by the API-compatibility work,
  -- where it made `Int → Nat` invisible). This check now pins the fix: schema
  -- and decoder agree that -1 is not a `Nat`.
  let natSchema := Json.Schema.schemaOf Nat
  check t "json-schema finding closed: Nat schema refuses -1, as Nat's decoder does"
    (!(Json.Schema.validate natSchema (.num ⟨-1, 0⟩)).isOk &&
      !(Json.decode (α := Nat) (.num ⟨-1, 0⟩)).isOk)

  /- ## The tool surface (McpToolSurface): derived from the dispatched list, read back -/
  let ts := (testServer key).tools.map (·.tools) |>.getD []
  let surf := ToolSurface.Surface.ofTools ts
  check t "tool surface: one entry per dispatched tool, sorted by name"
    (surf.names == (ts.map (·.name.val)).mergeSort (· ≤ ·)) s!"{surf.names}"
  check t "tool surface: renders and reads back to the same bytes" surf.roundTrips
  check t "tool surface: an entry's input is the schema tools/list publishes, translated"
    (ts.all fun tl => match surf.tools.find? (·.name == tl.name.val) with
      | some e => Rfc8259.jsonText e.input.toJson == Rfc8259.jsonText (ApiCompat.Wire.ofSchema tl.inputSchema).toJson
      | none => false)
  let unm : ToolSurface.Surface :=
    ⟨[{ name := "r", input := .unmodelled "a recursive type" (JsonValue.obj [("$ref", .str "#/T")]), output := none }]⟩
  check t "tool surface: an unmodelled schema reads back, and is compared by equality"
    (unm.roundTrips && (ToolSurface.breaks unm unm).isEmpty &&
      !(ToolSurface.breaks unm ⟨[{ name := "r", input := .unmodelled "x" (JsonValue.obj [("$ref", .str "#/U")]), output := none }]⟩).isEmpty)
  /- ## The publication rule and annotations, on a real structured tool -/
  let d := summer.descriptor
  check t "descriptor: the arguments' schema is published closed (the guardrail)"
    (anyClosed d.inputSchema) (jsonText d.inputSchema)
  check t "descriptor: the result's schema refuses an undeclared key nowhere (the publication rule)"
    (match d.outputSchema with | some o => !anyClosed o | none => false)
    (d.outputSchema.map jsonText |>.getD "none")
  let se := ToolSurface.Entry.ofTool summer
  check t "surface: a tool's entry records its results as published open, and its annotations"
    (se.results == .open && se.hints == some { readOnly := some true, openWorld := some false })
  let ss : ToolSurface.Surface := .ofTools [summer, stepper]
  check t "surface (format 2): results and annotations read back, byte for byte" ss.roundTrips
  let v1Json := JsonValue.obj [("format", ToolSurface.formatTagV1),
    ("tools", JsonValue.arr [JsonValue.obj [("name", "summer"), ("input", se.input.toJson),
      ("output", (se.output.map (·.toJson)).getD JsonValue.null)]])]
  check t "surface (format 1): still read — results closed, annotations unrecorded"
    (match ToolSurface.Surface.ofJson v1Json with
      | .ok s1 => s1.tools.all fun e => e.results == .closed && e.hints.isNone
      | .error _ => false)
  let s1 := (ToolSurface.Surface.ofJson v1Json).toOption.getD ⟨[]⟩
  check t "a format-1 release's clients are served by today's summer: its permissions are all promised away"
    (ToolSurface.breaks s1 ss).isEmpty (reprStr (ToolSurface.breaks s1 ss))
  let writer : ToolSurface.Surface :=
    ⟨[{ se with hints := some { readOnly := some false } }]⟩
  check t "…but a writing tool against unrecorded annotations is a break that says so"
    (match ToolSurface.breaks s1 writer with
      | ToolSurface.Break.widened "summer" .modifies false :: _ => true | _ => false)
  check t "an annotations object with an unknown hint does not read"
    ((ToolSurface.Hints.ofJson (JsonValue.obj [("readOnlyHnt", true)])).toOption.isNone)
  check t "format 2 requires `annotations` (null = unrecorded), so a promise cannot be dropped by omission"
    ((ToolSurface.Surface.ofJson (JsonValue.obj [("format", ToolSurface.formatTag),
      ("tools", JsonValue.arr [JsonValue.obj [("name", "summer"), ("input", se.input.toJson),
        ("output", JsonValue.null), ("results", "open")]])])).toOption.isNone)
  -- backfill: refused when a tool's recorded shapes differ, kept with its evidence when they do not
  let rel1 : ToolSurface.Release := { name := "c1", surface := s1, established := some "read off the binary" }
  check t "backfill-hints: today's annotations recorded for an unchanged release, with the evidence kept"
    (match ToolSurface.backfillHints ss rel1 "Tools.lean unchanged since c1" with
      | .ok r => r.surface.tools.all (·.hints == se.hints) &&
          r.established == some "read off the binary; annotations recorded after the fact: Tools.lean unchanged since c1"
      | .error _ => false)
  let changed : ToolSurface.Surface := .ofTools [stepper]
  check t "backfill-hints: refused when the release's tool is not served today"
    (ToolSurface.backfillHints changed rel1 "x").toOption.isNone
  check t "backfill-hints: refused for annotations already recorded"
    (ToolSurface.backfillHints ss { rel1 with surface := ss } "x").toOption.isNone
  let ledE : ToolSurface.Ledger := ⟨[rel1]⟩
  check t "ledger: `established` reads back"
    (match ToolSurface.Ledger.ofJson ledE.toJson with
      | .ok l => (jsonText l.toJson) == (jsonText ledE.toJson) | .error _ => false)

  let led : ToolSurface.Ledger := ⟨[{ name := "c0", surface := surf }, { name := "c1", surface := ⟨[]⟩, retired := some "gone" }]⟩
  check t "tool ledger: renders and reads back (retirement kept)"
    (match ToolSurface.Ledger.ofJson led.toJson with
      | .ok l => (jsonText l.toJson) == (jsonText led.toJson) | .error _ => false)
  check t "tool ledger: a retirement without a reason does not read"
    ((ToolSurface.Ledger.ofJson (JsonValue.obj [("format", ToolSurface.formatTag),
      ("releases", JsonValue.arr [JsonValue.obj [("name", "c"), ("tools", JsonValue.arr []), ("retired", "  ")]])])).toOption.isNone)
  check t "tool ledger: today's surface serves every unretired release (and a retired one binds nothing)"
    (ToolSurface.problems led surf).isEmpty
  check t "tool ledger: dropping every tool breaks the unretired release's clients"
    ((ToolSurface.problems led ⟨[]⟩).length == surf.tools.length && !surf.tools.isEmpty)


  /- ## Paging a list result (`Mcp.Page`): a page, and the chain -/
  let pkeys : List String := (List.range 25).map toString
  check t "page: the first page is the first `limit` keys, with the last one's key as the cursor"
    (match Page.page id pkeys none 10 with
     | .ok (items, next) => items = pkeys.take 10 && next = some "9"
     | .error _ => false)
  check t "page: a cursor continues after the element it names"
    (match Page.page id pkeys (some "9") 10 with
     | .ok (items, next) => items = (pkeys.drop 10).take 10 && next = some "19"
     | .error _ => false)
  check t "page: the last page mints no cursor" 
    (match Page.page id pkeys (some "19") 10 with
     | .ok (items, next) => items = pkeys.drop 20 && next = none
     | .error _ => false)
  check t "page: following the cursors is the listing, in order, once"
    ((Page.chainOf (Page.pager id 10) pkeys (pkeys.length + 1) none).flatten = pkeys)
  check t "page: no page of the chain is longer than the limit"
    ((Page.chainOf (Page.pager id 7) pkeys (pkeys.length + 1) none).all fun p => p.length ≤ 7)
  check t "page: limit 0 is refused (a page that cannot progress)"
    (match Page.page id pkeys none 0 with
     | .error .zeroLimit => true
     | _ => false)
  check t "page: a cursor naming no element of the listing is refused, and says so"
    (match Page.page id pkeys (some "nope") 10 with
     | .error (.unknownCursor _) => true
     | _ => false)
  check t "page: an empty listing is one page of nothing, and ends"
    (match Page.page id ([] : List String) none 10 with
     | .ok (items, next) => items = [] && next = none
     | .error _ => false)

  /- ## The client reads every tool's schemas and checks its calls -/
  McpClientSchemaChecks.run (fun n ok d => check t n ok d)
  /- ## Pagination and re-listing -/
  McpClientSchemaChecks.runListing (fun n ok d => check t n ok d)
  /- ## Delegated authority: the attacks, end to end -/
  McpAuthorityChecks.run (fun n ok d => check t n ok d)

  let r := ← t.get
  IO.println s!"mcptest: {r.passed}/{r.passed + r.failed} checks passed"
  if r.passed + r.failed == 0 then
    IO.println "REFUSING: zero checks ran"
    return 1
  -- Reported to the CI gate as a typed `Check.Outcome`, once per process.
  let code ← Check.reportCounts "mcptest" r.passed r.failed
  -- Exit now, not when every task has finished: a cancellation defect leaves
  -- a handler's thread blocked forever, and the runtime would wait for it at
  -- the end of `main`. The checks above have already failed it (each wait has
  -- a patience); this keeps that a failure of the run, never a hung gate.
  (← IO.getStdout).flush
  IO.Process.exit code.toUInt8
