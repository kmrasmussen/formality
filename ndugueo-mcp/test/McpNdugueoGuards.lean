-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import McpNdugueo
import Mints
import ModuleView.Fixture.Mint
import ImportGuard
import ImportGuard.Analysis

/-!
# ndugueo-mcp's guards: the binding's axiom audit and closures

The Ndugueo binding's half of the protocol package's guard file: the protocol
core holds its own. Plain (not a
`module`), because `#forbid_runtime_imports`, `#uses` and the axiom audit refuse
inside one. Building this file IS running the checks.
-/

open Lean Elab Command

/-! ## A resource server is not a relying party

This package's
closure names no module of the sign-in glue and no OIDC, because it requires
the resource-server package and not the sign-in layer. The missing `require` is
the strong fact; this pin is the loud one for the day a downstream
`LEAN_PATH` makes the name reachable, or someone adds the require back. -/

/-- info: import closure clear of [Auth, Oidc] -/
#guard_msgs in
#forbid_imports Auth Oidc

/-! ## RFC 9068 §4: the token guard verifies with ITS authorization server's keys

`Oauth.ResourceServer.verified x k` takes `k : AsKeys x.issuer`. Keys published
by `https://other.example`, handed to an endpoint expecting
`https://as.example`, do not elaborate. Mutation R13 (`tool/mutations-rs.sh`)
relaxes the index. The same pin for the local admission is
`OauthRsOpenssl.All`'s. -/

namespace McpNdugueoGuards.AsKeysPin
/-- The issuers and resource the pin below is stated at. -/
def asIssuer : Oauth.Issuer := .ofLiteral "https://as.example"
def otherIssuer : Oauth.Issuer := .ofLiteral "https://other.example"
def resource : Oauth.ResourceIndicator := .ofLiteral "https://rs.example"
end McpNdugueoGuards.AsKeysPin

/--
error: Application type mismatch: The argument
  k
has type
  Oauth.AccessToken.AsKeys McpNdugueoGuards.AsKeysPin.otherIssuer
but is expected to have type
  Oauth.AccessToken.AsKeys
    (Oauth.AccessToken.Expected.ofRemote McpNdugueoGuards.AsKeysPin.asIssuer McpNdugueoGuards.AsKeysPin.resource).issuer
in the application
  Oauth.ResourceServer.verified
    (Oauth.AccessToken.Expected.ofRemote McpNdugueoGuards.AsKeysPin.asIssuer McpNdugueoGuards.AsKeysPin.resource) k
-/
#guard_msgs in
example {rs : Ndugueo.Reads} (h : rs.declaresAuthorization = true)
    (k : Oauth.AccessToken.AsKeys McpNdugueoGuards.AsKeysPin.otherIssuer) (e : Oauth.ResourceServer.Endpoint) :=
  Oauth.ResourceServer.verified (Env := Unit)
    (.ofRemote McpNdugueoGuards.AsKeysPin.asIssuer McpNdugueoGuards.AsKeysPin.resource) k e h

/-! ## The axiom audit

Every proof-carrying declaration (theorems AND definitions, CI.md §1, Check B)
of this package's modules — selected by the module that declares it, not by
namespace, because the namespaces (`McpHttp`, `McpProgram`, `McpAuthz`) are
shared with formality-mcp, whose `McpGuards` audits its own share — rests on
nothing beyond `propext`, `Quot.sound`, `Classical.choice` and OpenSSL's two
verifier axioms (`Crypto.Prim.Openssl.rs256Verify_standard`,
`es256Verify_standard`: the native bearer guard verifies through OpenSSL). The
count is not pinned (formality-mcp's `McpGuards` says why: 30 mechanical
re-pins in five weeks); an empty population is an error, and a partial one
(the module view) is refused by `refuseInModule`. -/

/-- The audit, as a named command so that the module-view control below runs
it unchanged. Refuses inside a `module` for the reason formality-mcp's
`McpGuards.axiomAudit` gives. -/
def McpNdugueoGuards.axiomAudit : CommandElabM Unit := do
  Formality.ModuleView.refuseInModule "McpNdugueoGuards' axiom audit"
    "an imported theorem, or an imported `def` that is not `@[expose]`d, is an \
axiom with no value and falls out of the census, and imported `private` \
declarations are absent, so most of the population is never examined"
  let env ← getEnv
  let standard := [``propext, ``Quot.sound, ``Classical.choice]
  let hostAxioms := [``Crypto.Prim.Openssl.rs256Verify_standard,
    ``Crypto.Prim.Openssl.es256Verify_standard]
  let inPackage (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => match env.header.moduleNames[i.toNat]? with
      | some m => (`McpNdugueo).isPrefixOf m
      | none => false
    | none => false
  let mut decls : Nat := 0
  let mut theorems : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (n, ci) in env.constants.toList do
    unless inPackage n do continue
    if n.isInternal then continue
    let isProofCarrying := match ci with
      | .thmInfo _ | .defnInfo _ => true
      | _ => false
    unless isProofCarrying do continue
    decls := decls + 1
    if ci.isTheorem then theorems := theorems + 1
    let axs ← liftCoreM (collectAxioms n)
    let foreign := axs.filter (fun a => !standard.contains a && !hostAxioms.contains a)
    unless foreign.isEmpty do bad := bad.push (n, foreign)
  for (n, axs) in bad do
    logError m!"{n} depends on {axs.toList}"
  if decls == 0 || theorems == 0 then
    logError m!"the audit examined {decls} declarations ({theorems} theorems): an empty population is not a pass"
  logInfo m!"audited the declarations of the McpNdugueo modules: {bad.size} rest on a non-standard axiom other than OpenSSL's verifier axioms"

/--
info: audited the declarations of the McpNdugueo modules: 0 rest on a non-standard axiom other than OpenSSL's verifier axioms
-/
#guard_msgs in
run_cmd McpNdugueoGuards.axiomAudit

/-! The refusal, seen (the control formality-mcp's `McpGuards` runs for its
audit, run for this one): in an environment assembled at the exported level
from formality-core's `module` fixture, the audit refuses rather than
reporting an empty pass. -/
/--
error: McpNdugueoGuards' axiom audit refuses to run inside a `module`. Here the environment is built at the exported level, so an imported theorem, or an imported `def` that is not `@[expose]`d, is an axiom with no value and falls out of the census, and imported `private` declarations are absent, so most of the population is never examined; its answer would be an under-report that reads like a pass. Run it from a file without a `module` header (such a file imports everything, at the private level), or make McpNdugueoGuards' axiom audit module-aware first and lift this refusal in the same change.
-/
#guard_msgs in
run_cmd do
  let env ← Formality.ModuleView.importAsModule #[`ModuleView.Fixture.Mint]
  Formality.ModuleView.withEnvironment env McpNdugueoGuards.axiomAudit

/-! ## Nothing in this closure opens a token response's access token

A census pin that spans two packages FORCES the dependency it was meant to
observe, so this one stays inside this package's closure: no declaration here
applies `Oauth.TokenResponse.accessToken` at all, which includes the MCP
client. -/

/--
info: uses of Oauth.TokenResponse.accessToken (declarations whose value applies it; theorems excluded):
  (none)
-/
#guard_msgs in
#uses Oauth.TokenResponse.accessToken

/-! ## No `Lean*` module at run time

The run-time import closure of every library this package builds holds no
`Lean*` module — JSON is `formality-rfc8259`'s `JsonValue` and
`formality-json`'s codecs, and libLean is linked by none of them. Each module
also carries `#lean_free_at_runtime` (the compiler's own rule, per module);
these are the closures, walked from the roots an application imports. A stale
import of a parser package's Lean bridge, or the RFC 7591 request of the OAuth
client, is the kind of path that would break this. Seen failing (mutation L0 in
`tool/mutations-json.sh`: a `Lean` import
in `Mcp.JsonRpc` with its own pin removed) before passing. -/

/-- info: run-time import closure of McpNdugueo.Http clear of [Lean] -/
#guard_msgs in
#forbid_runtime_imports from McpNdugueo.Http : Lean

-- The cancellation checks mint a test reading of the clocks
-- (`Ndugueo.Testing.requestTime`); the served endpoint never does.
/-- info: run-time import closure of McpNdugueo clear of [NdugueoTesting] -/
#guard_msgs in
#forbid_runtime_imports from McpNdugueo : NdugueoTesting

/-- info: run-time import closure of McpNdugueo.Http.Introspection clear of [Lean] -/
#guard_msgs in
#forbid_runtime_imports from McpNdugueo.Http.Introspection : Lean

/-- info: run-time import closure of McpNdugueo.Http.Push clear of [Lean] -/
#guard_msgs in
#forbid_runtime_imports from McpNdugueo.Http.Push : Lean

/-- info: run-time import closure of McpNdugueo.Authz clear of [Lean] -/
#guard_msgs in
#forbid_runtime_imports from McpNdugueo.Authz : Lean

/-- info: run-time import closure of McpNdugueo.Program clear of [CryptoOpenssl.Aead.Openssl,
 Mcp.State.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Es256Sign,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.Token,
 Tls.Native,
 SQLite] -/
#guard_msgs (whitespace := lax) in
#forbid_runtime_imports from McpNdugueo.Program : CryptoOpenssl.Aead.Openssl Mcp.State.Openssl CryptoOpenssl.Rsa
  CryptoOpenssl.RsaSign CryptoOpenssl.Es256 CryptoOpenssl.Es256Sign CryptoOpenssl.Hmac CryptoOpenssl.Token Tls.Native SQLite

/-! **The guarded program route, Worker-linkable.**
The reply type and the Origin screen live apart from `McpHttp` (whose closure
reaches the native token guard and the introspection client); they and the
route reach the resource-server role only through its Worker-linkable half
(`Oauth.ResourceServer.Bearer`, `Oauth.ResourceServer.Certified`), so the
roots forbidden are the native modules by name, not `Auth`. And **the wall
is gone**: until formality-crypto's slice 1b the certificate's key types and
specification constants sat beside their `@[extern]` (`Crypto.Rsa`,
`Crypto.Es256`), and these pins carried that reach as an expected error; now
`Crypto.Rsa` and `Crypto.Es256` are forbidden like every other OpenSSL
module, and hold. (`Crypto.Random` is not forbidden: `Mcp.State` reaches it
through `Crypto.Aead.Core`'s nonce type, as before this branch; it names no
OpenSSL symbol.) Seen failing: R1, R2, W1–W4 (`tool/mutations-program.sh`). -/

/--
info: run-time import closure of McpNdugueo.Http.Reply clear of [OauthRsOpenssl.Verified,
 OauthRsOpenssl.Introspection,
 OauthOpenssl.AsKeys,
 Oauth.State,
 Oauth.Rfc.Rfc7636,
 Oauth.Rfc.Rfc6749,
 Oauth.Rfc.Rfc9207,
 JoseOpenssl.Rfc.Rfc7515.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 OauthOpenssl.Rfc.Rfc9068,
 OauthOpenssl.Rfc.Rfc7662,
 CryptoOpenssl.Aead.Openssl,
 CryptoOpenssl.Prim.Openssl,
 Mcp.State.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Es256Sign,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.Token,
 Tls.Native,
 SQLite,
 OrmSqlite.Run,
 Lean]
-/
#guard_msgs (whitespace := lax) in
#forbid_runtime_imports from McpNdugueo.Http.Reply : OauthRsOpenssl.Verified OauthRsOpenssl.Introspection
  OauthOpenssl.AsKeys Oauth.State Oauth.Rfc.Rfc7636 Oauth.Rfc.Rfc6749 Oauth.Rfc.Rfc9207
  JoseOpenssl.Rfc.Rfc7515.Openssl CryptoOpenssl.Sha256.Openssl OauthOpenssl.Rfc.Rfc9068
  OauthOpenssl.Rfc.Rfc7662 CryptoOpenssl.Aead.Openssl CryptoOpenssl.Prim.Openssl Mcp.State.Openssl CryptoOpenssl.Rsa
  CryptoOpenssl.RsaSign CryptoOpenssl.Es256 CryptoOpenssl.Es256Sign CryptoOpenssl.Hmac CryptoOpenssl.Token Tls.Native SQLite
  OrmSqlite.Run Lean

/--
info: run-time import closure of McpNdugueo.Http.Metadata clear of [OauthRsOpenssl.Verified,
 OauthRsOpenssl.Introspection,
 OauthOpenssl.AsKeys,
 Oauth.State,
 Oauth.Rfc.Rfc7636,
 Oauth.Rfc.Rfc6749,
 Oauth.Rfc.Rfc9207,
 JoseOpenssl.Rfc.Rfc7515.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 OauthOpenssl.Rfc.Rfc9068,
 OauthOpenssl.Rfc.Rfc7662,
 CryptoOpenssl.Aead.Openssl,
 CryptoOpenssl.Prim.Openssl,
 Mcp.State.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Es256Sign,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.Token,
 Tls.Native,
 SQLite,
 OrmSqlite.Run,
 Lean]
-/
#guard_msgs (whitespace := lax) in
#forbid_runtime_imports from McpNdugueo.Http.Metadata : OauthRsOpenssl.Verified OauthRsOpenssl.Introspection
  OauthOpenssl.AsKeys Oauth.State Oauth.Rfc.Rfc7636 Oauth.Rfc.Rfc6749 Oauth.Rfc.Rfc9207
  JoseOpenssl.Rfc.Rfc7515.Openssl CryptoOpenssl.Sha256.Openssl OauthOpenssl.Rfc.Rfc9068
  OauthOpenssl.Rfc.Rfc7662 CryptoOpenssl.Aead.Openssl CryptoOpenssl.Prim.Openssl Mcp.State.Openssl CryptoOpenssl.Rsa
  CryptoOpenssl.RsaSign CryptoOpenssl.Es256 CryptoOpenssl.Es256Sign CryptoOpenssl.Hmac CryptoOpenssl.Token Tls.Native SQLite
  OrmSqlite.Run Lean

/--
info: run-time import closure of McpNdugueo.Http.Origin clear of [OauthRsOpenssl.Verified,
 OauthRsOpenssl.Introspection,
 OauthOpenssl.AsKeys,
 Oauth.State,
 Oauth.Rfc.Rfc7636,
 Oauth.Rfc.Rfc6749,
 Oauth.Rfc.Rfc9207,
 JoseOpenssl.Rfc.Rfc7515.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 OauthOpenssl.Rfc.Rfc9068,
 OauthOpenssl.Rfc.Rfc7662,
 CryptoOpenssl.Aead.Openssl,
 CryptoOpenssl.Prim.Openssl,
 Mcp.State.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Es256Sign,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.Token,
 Tls.Native,
 SQLite,
 OrmSqlite.Run,
 Lean]
-/
#guard_msgs (whitespace := lax) in
#forbid_runtime_imports from McpNdugueo.Http.Origin : OauthRsOpenssl.Verified OauthRsOpenssl.Introspection
  OauthOpenssl.AsKeys Oauth.State Oauth.Rfc.Rfc7636 Oauth.Rfc.Rfc6749 Oauth.Rfc.Rfc9207
  JoseOpenssl.Rfc.Rfc7515.Openssl CryptoOpenssl.Sha256.Openssl OauthOpenssl.Rfc.Rfc9068
  OauthOpenssl.Rfc.Rfc7662 CryptoOpenssl.Aead.Openssl CryptoOpenssl.Prim.Openssl Mcp.State.Openssl CryptoOpenssl.Rsa
  CryptoOpenssl.RsaSign CryptoOpenssl.Es256 CryptoOpenssl.Es256Sign CryptoOpenssl.Hmac CryptoOpenssl.Token Tls.Native SQLite
  OrmSqlite.Run Lean

/--
info: run-time import closure of McpNdugueo.Program.Route clear of [OauthRsOpenssl.Verified,
 OauthRsOpenssl.Introspection,
 OauthOpenssl.AsKeys,
 Oauth.State,
 Oauth.Rfc.Rfc7636,
 Oauth.Rfc.Rfc6749,
 Oauth.Rfc.Rfc9207,
 McpNdugueo.Http.Introspection,
 McpNdugueo.Http.Program,
 McpNdugueo.Authz,
 JoseOpenssl.Rfc.Rfc7515.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 OauthOpenssl.Rfc.Rfc9068,
 OauthOpenssl.Rfc.Rfc7662,
 CryptoOpenssl.Aead.Openssl,
 CryptoOpenssl.Prim.Openssl,
 Mcp.State.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Es256Sign,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.Token,
 Tls.Native,
 SQLite,
 OrmSqlite.Run,
 Lean]
-/
#guard_msgs (whitespace := lax) in
#forbid_runtime_imports from McpNdugueo.Program.Route : OauthRsOpenssl.Verified OauthRsOpenssl.Introspection
  OauthOpenssl.AsKeys Oauth.State Oauth.Rfc.Rfc7636 Oauth.Rfc.Rfc6749 Oauth.Rfc.Rfc9207
  McpNdugueo.Http.Introspection McpNdugueo.Http.Program McpNdugueo.Authz JoseOpenssl.Rfc.Rfc7515.Openssl CryptoOpenssl.Sha256.Openssl
  OauthOpenssl.Rfc.Rfc9068 OauthOpenssl.Rfc.Rfc7662 CryptoOpenssl.Aead.Openssl CryptoOpenssl.Prim.Openssl
  Mcp.State.Openssl CryptoOpenssl.Rsa CryptoOpenssl.RsaSign CryptoOpenssl.Es256 CryptoOpenssl.Es256Sign CryptoOpenssl.Hmac CryptoOpenssl.Token
  Tls.Native SQLite OrmSqlite.Run Lean

/-! **The Worker's admission** (`McpProgram.Worker`: local verification
through the crypto effect, `Jose.verifyByPrim`) and **the PEP as programs**
(`McpAuthz.Core`): what an application's `/mcp` links on a Worker, beside the
route. Clear of every native module above; `McpAuthz.Core` also of `McpHttp`
(the native endpoint). -/

/--
info: run-time import closure of McpNdugueo.Program.Worker clear of [OauthRsOpenssl.Verified,
 OauthRsOpenssl.Introspection,
 OauthOpenssl.AsKeys,
 Oauth.State,
 Oauth.Rfc.Rfc7636,
 Oauth.Rfc.Rfc6749,
 Oauth.Rfc.Rfc9207,
 McpNdugueo.Http.Introspection,
 McpNdugueo.Http.Program,
 McpNdugueo.Authz,
 JoseOpenssl.Rfc.Rfc7515.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 OauthOpenssl.Rfc.Rfc9068,
 OauthOpenssl.Rfc.Rfc7662,
 CryptoOpenssl.Aead.Openssl,
 CryptoOpenssl.Prim.Openssl,
 Mcp.State.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Es256Sign,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.Token,
 Tls.Native,
 SQLite,
 OrmSqlite.Run,
 Lean]
-/
#guard_msgs (whitespace := lax) in
#forbid_runtime_imports from McpNdugueo.Program.Worker : OauthRsOpenssl.Verified OauthRsOpenssl.Introspection
  OauthOpenssl.AsKeys Oauth.State Oauth.Rfc.Rfc7636 Oauth.Rfc.Rfc6749 Oauth.Rfc.Rfc9207
  McpNdugueo.Http.Introspection McpNdugueo.Http.Program McpNdugueo.Authz JoseOpenssl.Rfc.Rfc7515.Openssl CryptoOpenssl.Sha256.Openssl
  OauthOpenssl.Rfc.Rfc9068 OauthOpenssl.Rfc.Rfc7662 CryptoOpenssl.Aead.Openssl CryptoOpenssl.Prim.Openssl
  Mcp.State.Openssl CryptoOpenssl.Rsa CryptoOpenssl.RsaSign CryptoOpenssl.Es256 CryptoOpenssl.Es256Sign CryptoOpenssl.Hmac CryptoOpenssl.Token
  Tls.Native SQLite OrmSqlite.Run Lean

/-! **The Worker's introspecting admission** (`McpProgram.Introspecting`):
clear of every native module the local admission is clear of —
no native introspection client (`OauthRsOpenssl.Introspection`), no `…Openssl` mint, no
OpenSSL module, no relying-party flow (it form-encodes its credentials through
`Oauth.ClientSecretBasic`, not `Oauth.Rfc.Rfc6749`), no SQLite, and no
`Tls.Native`. A declared
`http.fetch` (`HttpClient.Declared`) would reach formality-tls's FFI module through
`HttpClient.Endpoint` → `Peer` → `Bearer` → `Http` → `Transport` → `Plain` →
`Tls.Native`; the closure reaches only the pure
`…Core` halves, and `Tls.Native` is folded into this pin. -/

/--
info: run-time import closure of McpNdugueo.Program.Introspecting clear of [OauthRsOpenssl.Verified,
 OauthRsOpenssl.Introspection,
 OauthOpenssl.AsKeys,
 Oauth.State,
 Oauth.Rfc.Rfc7636,
 Oauth.Rfc.Rfc6749,
 Oauth.Rfc.Rfc9207,
 McpNdugueo.Http.Introspection,
 McpNdugueo.Http.Program,
 McpNdugueo.Authz,
 JoseOpenssl.Rfc.Rfc7515.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 OauthOpenssl.Rfc.Rfc9068,
 OauthOpenssl.Rfc.Rfc7662,
 CryptoOpenssl.Aead.Openssl,
 CryptoOpenssl.Prim.Openssl,
 Mcp.State.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Es256Sign,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.Token,
 Tls.Native,
 SQLite,
 OrmSqlite.Run,
 Lean]
-/
#guard_msgs (whitespace := lax) in
#forbid_runtime_imports from McpNdugueo.Program.Introspecting : OauthRsOpenssl.Verified OauthRsOpenssl.Introspection
  OauthOpenssl.AsKeys Oauth.State Oauth.Rfc.Rfc7636 Oauth.Rfc.Rfc6749 Oauth.Rfc.Rfc9207
  McpNdugueo.Http.Introspection McpNdugueo.Http.Program McpNdugueo.Authz JoseOpenssl.Rfc.Rfc7515.Openssl CryptoOpenssl.Sha256.Openssl
  OauthOpenssl.Rfc.Rfc9068 OauthOpenssl.Rfc.Rfc7662 CryptoOpenssl.Aead.Openssl CryptoOpenssl.Prim.Openssl
  Mcp.State.Openssl CryptoOpenssl.Rsa CryptoOpenssl.RsaSign CryptoOpenssl.Es256 CryptoOpenssl.Es256Sign CryptoOpenssl.Hmac CryptoOpenssl.Token
  Tls.Native SQLite OrmSqlite.Run Lean

/-! **The one registration of formality-mcp** (`Effects.Registry`: where `IO`
enters a program). The native admission's effectful stage,
whose live interpreter is `Pending.establish`
(`McpHttp.establishRegistration`). A second registration anywhere in this
package's closure changes this list: a reviewed diff. -/

/--
info: uses of Effects.Registration.register (declarations whose value applies it; theorems excluded):
  McpHttp.establishRegistration  [McpNdugueo.Http.Program]
-/
#guard_msgs in
#uses Effects.Registration.register

open Lean Elab Command

/-- `#reaches R M` — `M` is in the run-time closure of `R`: the positive control
that the walk sees through the bindings, so a clean answer elsewhere is not
the walk being blind. -/
syntax (name := reachesCmd) "#reaches " ident ident : command

@[command_elab reachesCmd] def elabReaches : CommandElab := fun stx => do
  let env ← getEnv
  let root := stx[1].getId
  let target := stx[2].getId
  let edges (m : Name) : Option (Array Import) := do
    let idx ← env.getModuleIdx? m
    let data ← env.header.moduleData[idx.toNat]?
    return data.imports
  let w := ImportGuard.runtimeClosure edges root (env.header.moduleNames.size + 1)
  unless (w.reached.map (·.1)).contains target do
    throwError m!"{root} does not reach {target}"
  logInfo m!"{root} reaches {target}"

/-! ## The bindings DO reach Ndugueo (the positive control) -/

/-- info: McpNdugueo.Authz.Program reaches Ndugueo.Effect -/
#guard_msgs in
#reaches McpNdugueo.Authz.Program Ndugueo.Effect

/-- info: McpNdugueo.Program reaches Ndugueo.Effect -/
#guard_msgs in
#reaches McpNdugueo.Program Ndugueo.Effect
