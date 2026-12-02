-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpAuthz.Core
public import OauthRs.Certified

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

universe u

/-!
# `McpNdugueo.Authz.Certified` — the PEP for the evidence a guarded route admits

`execCertified` dispatches on `Oauth.ResourceServer.Certified` — a verified token is
`execLoaded`, an introspection answer `execIntrospected` under the window its
trust configures — over `PepOps`, so over ANY host. Nothing in it is Ndugueo's.

**Why it is in this package.** `Oauth.ResourceServer.Certified` lives in
`formality-oauth-rs`, and that package
requires Ndugueo (its guard is a Ndugueo guard), so the protocol core cannot
name `Certified` without its manifest naming the web framework. The role itself
is where the certificate is minted, and the framework-free OAuth base holds only
the certificates this one wraps: a version in `McpAuthz.Core` would need the
certificate's *type* in a package that does not require Ndugueo. So this module
stays here, with the definitions under their names
(`McpAuthz.execCertified`, `_verified`, `_introspected`).
-/

namespace McpAuthz

open Authz (App Body)

open Oauth.Introspection in
/-- **The PEP for a caller admitted under any trust** — the evidence a guarded
route admits (`Oauth.ResourceServer.Certified`), on any host: a verified token is
`execLoaded`, an introspection answer `execIntrospected` under the window its
trust configures. -/
def execCertified {A : App} {m : Type → Type u} [Monad m] (B : Authz.StoreBinding A) (ops : PepOps B.Tx m)
    {dec : DetailsDecoder (List A.Detail)} {t : Oauth.ResourceServer.Trust dec} :
    Oauth.ResourceServer.Certified t → Exec A m
  | .verified v => execLoaded B ops v
  | .introspected (window := w) i => execIntrospected B ops w i

open Oauth.Introspection in
/-- **Under local verification it is `execLoaded`** of the certificate's token. -/
theorem execCertified_verified {A : App} {m : Type → Type u} [Monad m] (B : Authz.StoreBinding A) (ops : PepOps B.Tx m)
    {dec : DetailsDecoder (List A.Detail)} {x : Oauth.AccessToken.Expected} {keys : Jose.JwkSet}
    (v : Oauth.AccessToken.VerifiedAccess keys x) {ε : Effects.Footprint A.Kind} {α : Type}
    (body : Body A ε α) :
    execCertified (dec := dec) B ops (.verified v) body = execLoaded B ops v body := rfl

open Oauth.Introspection in
/-- **Under introspection it is `execIntrospected` at the trust's window** — not
a window the caller or the answer chooses: the one the deployment configured
(`Trust.introspecting`). -/
theorem execCertified_introspected {A : App} {m : Type → Type u} [Monad m] (B : Authz.StoreBinding A) (ops : PepOps B.Tx m)
    {dec : DetailsDecoder (List A.Detail)} {r : RsIdentity} {keys : Jose.JwkSet} {w : AnswerWindow}
    (i : IntrospectedAccess keys r dec) {ε : Effects.Footprint A.Kind} {α : Type} (body : Body A ε α) :
    execCertified B ops (Oauth.ResourceServer.Certified.introspected (window := w) i) body
      = execIntrospected B ops w i body := rfl


/-! ## The certificate authorizes only the request it was checked for

`execCertified` acts on whatever certificate it is handed, whenever it is
handed it: a certificate kept from an earlier request — in an environment, a
cache, a server built once at boot — authorizes as well as a fresh one.
`execCertifiedAt now c` is the PEP for a request at `now` (the dispatcher's
reading for THAT request, `Ndugueo.RequestTime.now`): it acts only when `c`
was checked for it (`Oauth.ResourceServer.Certified.CheckedSince`, not
before `now`), and otherwise refuses every body before any operation. When it
acts it IS `execCertified` (`execCertifiedAt_since`): a verified call is still
one write and nothing else, an introspected one still reads its clock and
judges the answer's window at the instant it acts. -/

/-- What a body told its authority was checked for an earlier request gets. -/
def staleAuthority {A : App} {α : Type} : Except (ExecError A) α :=
  .error (.storage "the caller's authority was checked before this request; retry with a new request")

open Oauth.Introspection in
/-- **The PEP for a request at `now`**: `execCertified`, for a certificate
checked for this request; a refusal, with no operation, for one checked
before it. -/
def execCertifiedAt {A : App} {m : Type → Type u} [Monad m] (B : Authz.StoreBinding A) (ops : PepOps B.Tx m)
    {dec : DetailsDecoder (List A.Detail)} {t : Oauth.ResourceServer.Trust dec}
    (now : Nat) (c : Oauth.ResourceServer.Certified t) : Exec A m := fun body =>
  if c.CheckedSince now then execCertified B ops c body else pure staleAuthority

open Oauth.Introspection in
/-- Checked for this request: exactly `execCertified`. -/
theorem execCertifiedAt_since {A : App} {m : Type → Type u} [Monad m] (B : Authz.StoreBinding A)
    (ops : PepOps B.Tx m) {dec : DetailsDecoder (List A.Detail)} {t : Oauth.ResourceServer.Trust dec}
    {now : Nat} {c : Oauth.ResourceServer.Certified t} (h : c.CheckedSince now)
    {ε : Effects.Footprint A.Kind} {α : Type} (body : Body A ε α) :
    execCertifiedAt B ops now c body = execCertified B ops c body := by
  simp [execCertifiedAt, h]

open Oauth.Introspection in
/-- Checked before this request: refused, with no operation. -/
theorem execCertifiedAt_stale {A : App} {m : Type → Type u} [Monad m] (B : Authz.StoreBinding A)
    (ops : PepOps B.Tx m) {dec : DetailsDecoder (List A.Detail)} {t : Oauth.ResourceServer.Trust dec}
    {now : Nat} {c : Oauth.ResourceServer.Certified t} (h : ¬ c.CheckedSince now)
    {ε : Effects.Footprint A.Kind} {α : Type} (body : Body A ε α) :
    execCertifiedAt B ops now c body = pure staleAuthority := by
  simp [execCertifiedAt, h]

end McpAuthz
