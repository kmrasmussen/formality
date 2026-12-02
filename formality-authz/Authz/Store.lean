-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Introspected
public import Authz.Prog

public section
@[expose] section

/-!
# `Authz.Store` — the store the PEP runs against, as an interface

The PEP's runner has to do one thing against a store: run the model PEP on the
snapshot the store answers and commit the writes it decided, **in one
transaction**, or refuse. What a *transaction* is depends on the store: on
SQLite it is a database transaction type (the SQL package's `txnLoaded`),
on a Worker it is whatever that host's store backend interprets. This module
states only what the callers above the store — an MCP server's tool compiler
(`McpAuthz.execLoaded`), a guarded route — need: a type of transactions
and the two producers, so they are written once, against no database.

It exists because this package is C-free by design (a protocol package runs on
Workers, so the protocol release links no C): the MCP protocol
core must be able to run the PEP without its manifest naming SQLite.

## What it is, and what it is not

* `StoreBinding A` carries the transaction type `Tx` — indexed, like
  `Orm.Txn`, by the reason a body may abort with and the value it returns — and
  the two ways the PEP obtains the grant it runs under (`txnLoaded`: the grant
  row the verified token names, read in the same transaction;
  `txnIntrospected`: the grant the authorization server's fresh signed answer
  describes). Each aborts with `Authz.Refusal A.Req`.
* `TxnFailure` is how a transaction can end without committing, as the caller
  must tell it apart: the body ABORTED with its refusal (nothing written, the
  refusal is the answer), or the STORE failed (a database error, already
  rendered to text, since which errors a store has is the store's).

## The law it has

`StoreBinding` alone still has no behaviour: a type of transactions and two
functions into it. Its semantics is a **database for it**,
`Authz.DelegatedWrite.Database A B`, whose `exec` says what `B.Tx` does to the
database's states; the state a request leaves, `serve v body`, is DERIVED as
`(exec (B.txnLoaded v body) db).2` (likewise `serveIntrospected`), so it is not
a field an instance could fill with something other than the binding's
transaction. Relative to such a `D`, the law `B` owes is
`D.RefinesLoaded` (and `D.RefinesIntrospected`): **from a state `db` faithful to
the model store `s`, executing `B.txnLoaded v body`**

1. answers the model PEP's result, `(run v s body).result.mapError .aborted` —
   a refusal as the body's abort, never a storage failure;
2. leaves a state faithful to `s.commit (run v s body).written` — exactly the
   model's writes, the grant table untouched (`Store.commit_grants`);
3. leaves the state EQUAL to `db` when the model refuses.

The same for `txnIntrospected` against `runIntrospected` on `s.data`. Each
instance proves it of its own `exec` (the model store: `modelDatabase_refines*`;
SQLite: `txnLoaded_commitOn` and `serveLoaded`, per request — the instance is not
built yet, its gap G1 (b) in the package notes). What the callers prove stays
parametric: `McpAuthz.execLoaded_eq` says the PEP performs `ops.write
(B.txnLoaded v body)` and nothing else; `Database.execLoaded_eq` says that,
on a host whose `write` is `D.write`, the write leaves `D.serve v body db`; and
`Database.write_refinesLoaded` says a lawful `D`'s write answers and commits
what the model does. Storage failures are outside the law: a real connection
can fail, a database (a pure semantics) is one that does not on a faithful
state — the gap between them is the differential test's.

TheoDD-comment-required: made unrepresentable — `Database.serve` was a field
(any function of the request and the state); it is now derived from `exec` of
the binding's own transaction, so a database whose `serve` ignores its binding
has no inhabitant. `Database.execLoaded_eq` is the statement, and
tool/mutations.sh DW4 (`serve` ignoring the transaction) is seen to break it.
-/

namespace Authz

open Oauth.AccessToken Oauth.Introspection

/-- **How a store transaction ends without committing.** -/
inductive TxnFailure (ε : Type) where
  /-- The body chose to abort, with its own reason: rolled back, nothing written. -/
  | aborted (e : ε)
  /-- The store failed: rolled back or never begun. The text is the store's own
  rendering of its error. -/
  | storage (why : String)

/-- **What a store supplies for the PEP to run on it, for application `A`.** See
the module docstring. -/
structure StoreBinding (A : App) where
  /-- The store's transactions: abort reason, then result. -/
  Tx : Type → Type → Type
  /-- **The local producer**: the grant row the verified token names, read in
  the same transaction as the snapshot and the writes. -/
  txnLoaded : {jwks : Jose.JwkSet} → {x : Expected} → {ε : Effects.Footprint A.Kind} → {α : Type} →
    VerifiedAccess jwks x → Body A ε α → Tx (Refusal A.Req) α
  /-- **The introspection producer**: the grant the authorization server's signed
  answer describes, fresh at the decision instant by proof. -/
  txnIntrospected : {jwks : Jose.JwkSet} → {r : RsIdentity} → {dec : DetailsDecoder (List A.Detail)} →
    {ε : Effects.Footprint A.Kind} → {α : Type} →
    (w : AnswerWindow) → (i : IntrospectedAccess jwks r dec) → (now : Nat) → Fresh w i now →
    Body A ε α → Tx (Refusal A.Req) α

end Authz
