# formality-authz

The authorization model of the Formality stack. An endpoint acts **under a grant**, and the
grant — a set of OAuth scopes and a list of RFC 9396 rich authorization details — decides what
it may do. The package states, as theorems, that a handler's writes are exactly what the grant
permits, that no message is ever stored that the tenant did not consent to, and that delegated
and refreshed authority only ever narrows.

## The model, in four pieces

**The grant** (`Authz.Grant`) is one row: the OAuth scopes, the RAR `authorization_details` of
the application's own type `D`, the OAuth client, the account the token names, the resource the
token is for, and the identity of the **person who consented**. Nothing here knows an
application; `D` is a parameter.

**Identity and ownership** (`Formality.Ownership.Ident`, `Authz.Ownership`) carry two
certificates: an `Owner` — a signed-in principal together with the proof that its identity is
the resource's owner — and a `Delegated` — authority an agent holds under a grant, with the
proof that the application's chosen relation admits the grant's grantor. The package never
imports a sign-in library; a principal type and a way to read its identity are parameters.

**What an application declares** (`Authz.App`) is one value: its effect kinds and what each
kind needs from the grant (a scope, or an `authorization_details` entry), its **scope
hierarchy** (`scopeOrder`, with the flat vocabulary as an explicit choice and no default), its
calls and their results, its decision `Covered` over an AuthZEN-shaped request, its writes, the
model semantics of a call, its ownership policy (a required field, so there is no per-handler
flag to forget), and — optionally — the scopes whose consent governs a denied request, which is
where a step-up bridge for a counted budget is declared.

**The PEP** (`Authz.Prog`) runs a handler body `Prog A ε g α` — ordinary Lean, `do`-notation,
loops and helpers — against the live store. A body has no `IO`, no connection and no ORM
handle; its only contact with the world is `perform` on a call the application declared, and a
write capability is minted from the grant (an entry index into `authorization_details`, so a
grant with no entry of that type cannot write at all). The runner **re-decides every call**
against the tables, never against facts read at the start of the body, and a refusal writes
nothing.

`Authz.Pep` is the first application's instance (a rental-listing site: message landlords of
listings under a budget, this week, never share a phone number); `AuthzExample/Cards` is a
second one, built on the generic layer without touching the first.

## What is proved

Over the model store, with each theorem quantified as its statement says:

| theorem | what it states |
|---|---|
| `run_sound` (`Authz.Pep`) | for every body, every write the PEP makes is consented and no counted budget is overspent; the runner takes an `Oauth.AccessToken.VerifiedAccess` certificate, not a bare grant |
| `sendEndpoint_exact` (`Authz.Endpoint`) | the example endpoint's writes **equal** the permitted set — an equation, not a containment, so a PEP that writes nothing does not satisfy it |
| `reachable_sound` (`Authz.System`) | the same over the grant's whole life, interleaved with any database activity that leaves the ledger alone |
| `run_slice` (`Authz.Slice`) | the PEP's outcome on the slice of the store a grant can observe equals its outcome on the whole store — which is what makes the SQL refinement one lemma instead of a second semantics |
| `interp_trace`, `run_footprint_refused`, `interp_admitted` (`Authz.Prog`) | the trace of a run, the refusal of a call outside the declared footprint, and admission of a permitted call — for every application |
| `DerivedFrom.attenuates`, `DerivedFrom.never_widens` (`Authz.Attenuation`) | a child grant minted by `derive` — a token exchange or a narrowing refresh — holds no scope and no entry its parent did not, keeps the parent's ledger, account and grantor, and stays this way at any depth |
| `exchange_grant`, `exchange_attenuates`, `exchange_resource`, `exchange_exp_le`, `exchange_bounded` (`Authz.Delegation`) | token exchange mints a row through `derive`; never wider; the same audience; the child expires no later than its parent; every lineage stays within the configured depth cap |
| `exchange_lineage`, `exchange_actChain`, `exchange_actChain_suffix` | the act chain is prepended to, never splices: a child's lineage is its parent's with the child in front |
| `revokeFamily_revokes`, `revokeFamily_inactive`, `revokeFamilies_*` | revoking a row revokes every descendant, down to the depth cap; no token naming a revoked family row loads afterwards |
| `exchange_slice` (`Authz.Delegation`) | the exchange endpoint decides on a bounded slice of the grant table — the subject row and its ancestors, `maxDepth` levels up |
| `scopesSupported_nodup`, `mem_scopesSupported` (`Authz.App`) | `scopes_supported` lists each scope once and is exactly the declaration |
| `implies_eq_of_not_narrower` (`Authz.ScopeOrder`) | a scope no generator names as its narrower side is implied only by itself |
| `decodeStoredJson_refuses_unknown`, `decodeEntry_*` (`Authz.Rar`) | every registered type decodes, an unknown one is refused, and the composed registry (`Registry.sum`) accepts exactly the union of the two applications' types — `sum_not_le_inl_inr` adds that no entry of one attenuates to one of the other |
| `ofClauses_render`, `render_injective` (a field of `Registry`) | a consent screen written from an entry's clauses reproduces it exactly: what the user saw is what is granted |

`Formality.Spec` is used where the property has a plausible wrong implementation: each
counter in `Authz.Pep`, `Authz.Delegation`, `Authz.Consent`, `Authz.Rar` and `Authz.Attenuation`
is an implementation someone would write (a minter with a fresh ledger, a loader that checks the
root's client, a revoker that takes direct children only, a consent template that drops the
withheld fields), and the build checks that the real one is not it.

## The modules

| module | what it holds |
|---|---|
| `Authz` | the umbrella module: the package's public import |
| `Authz.Grant` | the grant, the row, the loader from a verified token |
| `Authz.App`, `Authz.Prog` | the application's declaration, and the one PEP with its theorems |
| `Authz.ScopeOrder` | the scope preorder, decided by a finite digraph's reachability |
| `Authz.Rar`, `Authz.Rar.Sum` | what an application registers for its RAR types, and one server hosting two applications |
| `Authz.Detail`, `Authz.Detail.Registry` | the first application's `contact-landlord` type and its registration |
| `Authz.Pdp`, `Authz.Pep` | the decision as a proposition over an AuthZEN request, and the first application's instance |
| `Authz.Endpoint`, `Authz.System`, `Authz.Slice` | the endpoint's exact writes, the same over a grant's life, and the observation slice |
| `Authz.Consent` | the consent screen, a lossless view of an entry |
| `Authz.Attenuation`, `Authz.Exchange`, `Authz.Delegation` | `derive` and its laws; the exchange for one application's type; the exchange row, act chain, depth cap, expiry and family revocation |
| `Authz.Supersede` | a re-consent continues its grant: a new row id, the same ledger key |
| `Authz.Introspected`, `Authz.Pep.Introspected` | the PEP when the grant row lives at the authorization server (RFC 7662 introspection, RFC 9701 signed), and the first application's theorems under it |
| `Authz.Ident`, `Authz.Ownership` | identity, and the owner and delegated-authority certificates |
| `Authz.Store` | the transaction interface a store backend implements |
| `Authz.All`, `Authz.Core` | the audit roots: `#forbid_imports` over the whole package (no OIDC, no sign-in glue, no database, no native crypto) |
| `AuthzExample` | compile-time refusals (no `IO` in a handler body, no write without a consented entry), a second application over the generic layer, byte identity of the stored column, and the pinned `#print axioms` audit |

## The honest wall

* **The database is a separate package.** This package links no C and no database; the SQL
  binding is its own package, on top of this one. Every theorem here is over the **model**
  store; the binding's theorems are relative to a stated faithfulness assumption (a database
  returns the rows the model says), and are checked by a differential oracle and a concurrency
  test in that package, not here.
* **Withholding is syntactic.** "Never share my phone number" is stated over the withheld value
  as the model reads it; a paraphrase the type does not recognise is not caught.
* **Consent ends at the clause list.** The lossless-screen theorem covers the entry's fields —
  what a consent form says beyond them is not a fact this package states.
* **Reads are not authorized.** The PEP authorises writes; a read is gated by a scope, not by
  the RAR entry's budget.
* **The chain is not read by the decision.** The PEP decides on the current actor alone
  (RFC 8693 §4.1, in its strongest form), so no policy of this package can consult a prior actor.
* **A native token check is not here.** The certificates (`VerifiedAccess`,
  `IntrospectedAccess`) are minted below; verifying a signature is the native host's.

## Building and using

```
lake build                 # Authz, AuthzExample and authztest (all default targets)
lake exe authztest         # the scenario, driven through the real runner
```

`AuthzExample` is a default target on purpose: it holds the pinned compile-time refusals and
the `#print axioms` audit, which `lake build` would otherwise never elaborate. `tool/mutations.sh`
is the mutation table — each entry a plausible wrong PEP, minter or revoker that must break the
build — and the workspace gate runs its `--check`.

The package has no library dependency beyond `formality-core`, `formality-oauth`,
`formality-jose`, `formality-effects` and `formality-graph`; `#forbid_imports` in `Authz.lean`
holds it to that.

## Depending on it

`formality-authz` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-authz"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-authz"
```

or in a `lakefile.lean`:

```lean
require «formality-authz» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-authz"
```

It requires `formality-core`, `formality-oauth`, `formality-jose`, `formality-effects`, `formality-graph`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
