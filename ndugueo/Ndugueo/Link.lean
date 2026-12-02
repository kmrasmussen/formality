-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Route

public section
@[expose] section

/-!
# Typed links — a URL that cannot name a route the app does not serve

## The defect this closes

A link in a view and a route in the server are two independent facts that merely
happen to agree. Nothing checks them against each other, so the failure is
silent, and it is discovered by a *human clicking the link*.

That is not hypothetical here. A blog app's route table opens by
describing this exact hazard:

> "A link in a view and a route in the server are the classic pair of
> independent facts that merely happen to agree. Rename `/u/:handle` to
> `/@:handle` and every `a (Url.path "u/...")` in the views still compiles and
> every one of them 404s."

It then proposes the fix — a dispatcher matching on the route inductive, so a
missing case is a compile error — and declines to build it, because "routing is
`ndugueo`'s job". Its `Route` enum therefore carries

```lean
/-- `/login` — owned by `ndugueo-auth`; this is only the link target. -/
| login
```

and the views render `<a href="/login">Sign in</a>` while nothing serves
`/login`. Clicking it returns 404. **The file that identified the hazard is the
file that shipped it** — which is the argument for putting the check in the
framework rather than in a convention each app is trusted to follow.

TheoDD-comment-required: made unrepresentable — `Mounted app.routes` replaces
  the free-floating URL string, so a link to an unserved route has no
  inhabitant. The defect is not ruled out by a theorem that someone must
  remember to state; there is no well-typed term denoting it. Pinned
  additionally by `Ndugueo.linkMountedSpec` in `Ndugueo.Theory`, whose `counter`
  is this exact bug.

## The mechanism, and why it is this shape

**Ur/Web's insight, which is the only prior art that actually solves this: do
not have a URL vocabulary at all.** In Ur/Web a link is not a string and not a
route-name enum — it is a reference to the page *function*, and the compiler
derives the URL from it. Linking to something is what mounts it, so
"declared but not served" has no inhabitant because there is no separately
maintained served table to drift from.

Ndugueo cannot copy that literally (it is not a whole-program compiler, and
`AnyRoute` erases its type indices), but it can copy the property. A `Mounted`
is a path and method **plus evidence that the pair occurs in a specific route
list**:

```lean
structure Mounted {Env : Type} (routes : List (AnyRoute Env)) where
  method : Method
  path   : String
  mounted : servesRoute routes method path = true
```

The index is the app's *actual* route list — the same `List (AnyRoute Env)` the
dispatcher calls `findRoute` on and the same one `buildDoc` generates OpenAPI
from. So the link vocabulary is not a parallel declaration that has to be kept
in step; it is a projection of the served table. There is one fact, and a link
is evidence about it.

`servesRoute` is `Bool`-valued rather than a `Prop`, deliberately: a boolean
equation is closed by `by decide`, which the kernel evaluates at elaboration
time. That is what makes the check happen at *compile* time rather than at
startup or on the first request.

## What a developer sees when it fires

Writing a link to a route the app does not serve is not a failing test. It is a
type error, and elaboration stops:

```
error: Tactic `decide` proved that the proposition
  servesRoute routes Method.get "/login" = true
is false
```

`mkLink` improves on that by carrying the offending path in the message. Either
way the build does not produce a binary, which is the bar: *the compiler refuses
the broken program*, so there is nothing for a human — or a Playwright script —
to discover later.

## Cross-package routes: the case that caused the bug

`/login` genuinely lives in another package. A design that only works inside one
package would not have caught the 404 that motivated it, so composition is the load-bearing
part rather than an extra.

The answer is that packages contribute **route lists**, not route *names*. A
package exports `List (AnyRoute Env)`; an app builds its table by appending
them; and `mountedAppend` / `mountedPrepend` transport a `Mounted` proved
against one contribution into the combined table. So a sign-in library can hand
out links to its own routes, and those links stay valid exactly as long as the
app actually mounts that package's routes.

This is strictly better than the two mainstream answers. Next.js and FastAPI
both give up and use strings — `<Link href="/login">` and `url_for("login")`
are unchecked, and the second is checked only at runtime against a registry.
Servant checks membership in a *type* (`IsElem`), but `safeLink`'s `Proxy api`
has no connection to the value passed to `serve`, so a link into a declared-but-
unserved endpoint compiles and 404s — the same defect this module closes. Yesod
gets it right for a different reason: Template Haskell generates the dispatcher
from the same value as the constructors, so declaring a route forces serving it.

## The honest wall

Three things this does not do, stated rather than left to be discovered:

1. **Path *parameters* are not typed.** `servesRoute` compares the registered
   path string, so a route registered as `/u/:handle` is linkable only as the
   literal `"/u/:handle"`. Building `/u/alice` needs a substitution step this
   module does not provide, and `mkLinkRaw` is the escape hatch that skips the
   check entirely. Closing it means route paths become a structured type
   (segments and captures) rather than a `String`, which is a larger change to
   `Route.path` and every registration site. **This is the biggest remaining
   gap** and it is why `Mounted` is about the *pattern*, not the rendered URL.

2. **The evidence is about a route list, not about a running server.** A
   `Mounted routes` says the pair is in `routes`. If an app builds one list,
   proves links against it, and hands `run` a *different* list, the guarantee is
   void. `App.links` exists to make that hard — it derives the index from
   `app.routes` — but nothing forces a view to use it. Making that unrepresentable
   needs the app to be a single value the view is parameterised over, which is a
   design an application can adopt today and the framework cannot impose.

3. **It says nothing about whether the handler works.** A mounted route whose
   handler returns 500, or whose auth guard refuses, is a live link by this
   definition. This module is about the routing table, which is precisely the
   layer where the 404 came from.
-/

namespace Ndugueo

open Std.Http

/-- Does this route list serve `method` at `path`?

`Bool` rather than `Prop` on purpose: a boolean equation is discharged by
`decide`, so membership is settled by the kernel during elaboration. That is the
difference between a link the compiler checks and a link a startup assertion
checks.

The predicate is deliberately the same comparison `findRoute` dispatches with —
method equal and path equal after normalisation (`dispatchPath`). If those two
ever diverge, a link could be provably mounted and still 404, so
`link_agrees_with_findRoute` in `Ndugueo.Theory` pins them together. -/
def servesRoute {Env : Type} (routes : List (AnyRoute Env))
    (method : Method) (path : String) : Bool :=
  routes.any fun r => r.method == method && dispatchPath r.path == dispatchPath path

/-- A URL that is known to be served.

The index is the app's real route list, so this is not a second declaration of
what the app serves — it is *evidence about the first one*. A view that can only
build links this way cannot name a route the dispatcher does not have.

`mounted` is a proof field, so the value cannot be constructed without it. There
is no `Mounted` for `/login` unless `/login` is in the table: not "unlikely",
not "caught by review" — no inhabitant. -/
structure Mounted {Env : Type} (routes : List (AnyRoute Env)) where
  /-- The method the link uses. `get`, for anything a browser follows. -/
  method : Method
  /-- The path, exactly as registered in the route table. -/
  path : String
  /-- Evidence that `routes` serves this pair. Discharged by `decide`. -/
  mounted : servesRoute routes method path = true

/-- Build a link, checked at elaboration time.

The `by decide +kernel` default is the whole mechanism (the kernel, because
`servesRoute` compares normalised paths, and the normaliser reads a path
through `String.toList`, which elaboration-time `decide` does not unfold): writing `mkLink routes .get
"/login"` for a table without `/login` does not compile. The proof obligation is
an ordinary argument, so a caller with a proof from elsewhere (a package's own
lemma, `mountedAppend`) can pass it instead.

The error a developer sees when it fires names the path, so the message says
which link is dead rather than only that some decision failed. -/
def mkLink {Env : Type} (routes : List (AnyRoute Env))
    (method : Method) (path : String)
    (mounted : servesRoute routes method path = true := by
      first
        | decide +kernel
        | fail "this link names a route the app does not serve — \
                no route in the table matches this method and path")
    : Mounted routes :=
  { method, path, mounted }

/-- A `GET` link, which is what an `<a href>` is. The common case, so it does
not make every call site write `.get`. -/
def mkGet {Env : Type} (routes : List (AnyRoute Env)) (path : String)
    (mounted : servesRoute routes .get path = true := by
      first
        | decide +kernel
        | fail "this link names a route the app does not serve — \
                no GET route in the table has this path")
    : Mounted routes :=
  { method := .get, path, mounted }

/-- The URL to put in an `href`.

Total, and it cannot fail: the only way to hold a `Mounted` is to have proved
the route is served, so rendering one is unconditional. That is the point —
there is no error case to forget to handle. -/
def Mounted.href {Env : Type} {routes : List (AnyRoute Env)}
    (m : Mounted routes) : String := m.path

/-! ## Composition across packages

The case that caused the bug: `/login` lives in the sign-in library, not in the
app. Packages contribute route *lists*, and these transport evidence from a
contribution into the combined table — so a link handed out by another package
stays checked, and stays checked against what this app actually mounted. -/

/-- Serving is monotone in appending on the right: adding more routes never
un-serves one. The lemma the composition operators rest on. -/
theorem servesRoute_append_left {Env : Type} (a b : List (AnyRoute Env))
    (m : Method) (p : String) (h : servesRoute a m p = true) :
    servesRoute (a ++ b) m p = true := by
  simp only [servesRoute, List.any_append, Bool.or_eq_true]
  exact Or.inl h

/-- ...and in appending on the left. -/
theorem servesRoute_append_right {Env : Type} (a b : List (AnyRoute Env))
    (m : Method) (p : String) (h : servesRoute b m p = true) :
    servesRoute (a ++ b) m p = true := by
  simp only [servesRoute, List.any_append, Bool.or_eq_true]
  exact Or.inr h

/-- Transport a link proved against `a` into the combined table `a ++ b`.

This is what lets a package export links to its own routes. A sign-in library
proves `/login` is in *its* list; an app that mounts `authRoutes ++ appRoutes`
gets a link valid in the combined table without re-proving anything — and an app
that does *not* mount them cannot obtain the link at all, which is exactly the
property that was missing. -/
def mountedAppend {Env : Type} {a : List (AnyRoute Env)} (b : List (AnyRoute Env))
    (m : Mounted a) : Mounted (a ++ b) :=
  { method := m.method, path := m.path
  , mounted := servesRoute_append_left a b m.method m.path m.mounted }

/-- Transport a link proved against `b` into `a ++ b` — the same, for a package
mounted after the app's own routes. -/
def mountedPrepend {Env : Type} (a : List (AnyRoute Env)) {b : List (AnyRoute Env)}
    (m : Mounted b) : Mounted (a ++ b) :=
  { method := m.method, path := m.path
  , mounted := servesRoute_append_right a b m.method m.path m.mounted }

/-! ## The escape hatch, named so it can be found

Sometimes a URL genuinely is not a route of this app: an external site, or a
path with parameters substituted in (gap 1 above). Those need to be possible,
but they must not be the *easy* path, and they must be greppable. -/

/-- An unchecked link. **Not for internal routes.**

Named to be conspicuous and to be greppable, which is the discipline a single
named accessor establishes (the old `Rp.sessionCookieValue?`, now
`Auth.requireSession` over a declared read): one auditable definition beats N
string literals. Every use is a place the guarantee stops, so a reviewer can find them
all with one search rather than reading every view.

Legitimate uses: an off-site URL, and a path with a parameter substituted into a
`:capture` pattern until path parameters are typed. An internal link that is
merely inconvenient to prove is not a legitimate use — that is the check
working. -/
def mkLinkRaw {Env : Type} (_routes : List (AnyRoute Env)) (path : String)
    : String := path

end Ndugueo
