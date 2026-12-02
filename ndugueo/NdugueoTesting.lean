-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.RequestTime
import all Ndugueo.RequestTime

public section

/-!
# `NdugueoTesting` — the one place outside a dispatcher a `RequestTime` is minted

## Why it exists (2026-11-14)

`Ndugueo.RequestTime` is the dispatcher's reading of the clocks for one
request. Its constructor is private and it has no default, so nothing but a
host's dispatcher can hold one. That is what makes a
guard's expiry check fail **closed** when the stamp is missing — and it left
an in-process test no way to build a request the guard should **accept**. The
bearer guard paid for that by moving its tests onto a loopback server; the
session guard's move to the request's time would have paid
it again in six packages. The honest way out was always the same —
"a declared test mint under `#mints`, not a public
constructor" — and this is it.

## What makes it test-only, and what does not

The precedent is the TLS host's `Tls.Testing` (the one mint of `Tls.Waiver`),
and the shape is the same:

* **Its own library and its own top-level module**, `NdugueoTesting`, outside
  the `Ndugueo` library and outside the `Ndugueo.` module prefix. Nothing in
  the framework imports it.
* **The mint set is pinned.** `Ndugueo.All` pins `#mints Ndugueo.RequestTime`
  under `#guard_msgs`: exactly the framework's live reader
  (`RequestTime.readMs`, private, reached by a host's dispatcher through
  `import all`) and `Testing.requestTime` here, marked `CROSS-MODULE`. A third
  mint anywhere in the package changes the listing and stops the build.
* **Runtime closures are checked to be clear of it.** Every package that
  imports it in a test pins `#forbid_runtime_imports from <its served root> :
  NdugueoTesting` in its plain audit root, so an import of this module into
  anything that is deployed fails that package's build, naming the path.

What it does **not** do, stated: it cannot stop a deployed module that is not
covered by such a pin from importing it — a module system with no "test-only"
visibility has nothing to refuse it with — and the project's cross-module
forgery check is blind to it on purpose (it reads a package's own module
prefix, and the cross-module application here is the point). Both are the
`Tls.Testing` situation exactly. A tree-wide rule, "no executable outside a
suite has `NdugueoTesting` in its run-time closure", needs an audit the project
does not have.

**What a test may and may not conclude from it.** A context stamped here is a
context the dispatcher *could* have built; a test using it checks the guard's
decision at an instant, not the wiring that makes the instant the request's —
that is `Ndugueo.TimeTheory.prepare_time` and `statustest`'s `/t/time`.
-/

namespace Ndugueo.Testing

/-- **A reading of the clocks, chosen by a test**: the world's clock at `now`
and the application's at `appNow` (by default the same instant), `nowSub`
milliseconds into the second `now` (by default `0`).

For in-process tests only: a context stamped with it
(`Ndugueo.captureAt (some (requestTime n)) …`) is judged by a guard as a
request the dispatcher read at `n`. Never imported by a served module (see the
module docstring for the pins that check it). -/
def requestTime (now : Nat) (appNow : Nat := now) (nowSub : Fin 1000 := 0) : RequestTime :=
  ⟨now, appNow, nowSub⟩

/-- The reading's world clock is the one asked for. -/
theorem requestTime_now (now appNow : Nat) : (requestTime now appNow).now = now := by
  unfold requestTime; rfl

/-- The reading's application clock is the one asked for. -/
theorem requestTime_appNow (now appNow : Nat) : (requestTime now appNow).appNow = appNow := by
  unfold requestTime; rfl

/-- The reading's millisecond clock is the second and millisecond asked for. -/
theorem requestTime_nowMs (now appNow : Nat) (nowSub : Fin 1000) :
    (requestTime now appNow nowSub).nowMs = now * 1000 + nowSub.val := by
  unfold requestTime; rfl

end Ndugueo.Testing
