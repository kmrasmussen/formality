-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Prim
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Prim

public section

/-!
# `EffectsExample.Handler` — a web route handler with a typed effect

The point of this file is the **signature**, not the body:

```lean
def getConfig : EffRoute [.readsFS] ConfigReq ConfigResp
```

Compare a web framework's real shape (its route module):

```lean
structure Route (Deps In Out Err : Type) ... where
  handler : Deps -> In -> ContextAsync (Except Err Out)
```

The handler's return type is `ContextAsync (Except Err Out)` — an `IO`-shaped
monad that says nothing about what the handler does. A handler that reads a
config file and one that deletes `/` have the same type. This file changes that
one type and nothing else, which is deliberately the minimum-diff proposal:
**the migration is `ContextAsync X` → `Eff ε X` in one field of one structure.**

`Example/Negative.lean` then asserts, with `#guard_msgs`, that a read-only
handler **fails to compile** if it writes or opens a socket. That is the whole
value proposition and it is a build-breaking test, not a claim.
-/

namespace EffectsExample.Handler

open Effects Effects.Eff Effects.Prim

/-! ## The web route shape, effect-indexed

Simplified — no JSON codecs, no OpenAPI — because those are orthogonal and
already work. `ε` is the only new thing.
-/

/-- A route whose handler may use at most the capabilities in `ε`.

    Structurally identical to a web framework's `Route`, with `ContextAsync`
    replaced by `Eff ε`. The `ε` is the entire proposal. -/
structure EffRoute (ε : CapSet) (In Out : Type) where
  method : String
  path : String
  handler : In → Eff ε (Except String Out)

/-! ## A read-only handler -/

structure ConfigReq where
  key : String

structure ConfigResp where
  value : String

/--
**A genuinely read-only handler.** Its type says so, and the type is checked.

Nothing in the body is unusual — it is the code you would write anyway. That is
the ergonomics claim, and `EffectsExample/SiteHandler.lean` checks it against a
framework's actual handler type.
-/
def getConfig : EffRoute [Cap.readsFS] ConfigReq ConfigResp where
  method := "GET"
  path := "/config"
  handler req := do
    let exists? ← pathExists "config.txt"
    if !exists? then
      return .error "no config"
    let body ← readFile "config.txt"
    let hit := body.splitOn "\n" |>.find? (·.startsWith (req.key ++ "="))
    match hit with
    | none => return .error s!"no key {req.key}"
    | some line => return .ok { value := (line.drop (req.key.length + 1)).toString }

/-! ## A handler that legitimately needs more

Composition: a handler needing `readsFS` is callable from one permitting
`readsFS + writesFS`. The only syntactic cost is `.weaken` — one token — and the
`by decide` proof is discharged silently.
-/

structure LogReq where
  key : String

/-- Reads config AND writes a log line. Note the signature is the *union*, and
    it was written by a human rather than inferred into an unreadable expression
    — `Eff.bind` does not union the two sides. -/
def getConfigLogged : EffRoute [Cap.readsFS, Cap.writesFS] LogReq ConfigResp where
  method := "GET"
  path := "/config-logged"
  handler req := do
    -- calling the read-only handler from a wider context: one `.weaken`
    let r ← (getConfig.handler { key := req.key }).weaken
    (writeFile "access.log" s!"lookup {req.key}\n").weaken
    return r

/-! ## A pure handler

`Eff []` — no capabilities at all. This is the type a web framework's
`pureRoute` *wants* and cannot currently express: `pureRoute` builds a `Route`
whose handler is `fun _ i => pure (Except.ok (handler i))`, but its type is
still `ContextAsync (...)`, so a later edit can silently add a file read and
nothing complains. Here that edit does not compile — asserted in
`EffectsExample/Negative.lean` §4.
-/

def echo : EffRoute [] ConfigReq ConfigResp where
  method := "GET"
  path := "/echo"
  handler req := return .ok { value := req.key }

/-! ## Discharge: the server end

`main`-shaped code holds the root grant and runs handlers against it. Everything
below the grant is confined by its type.
-/

/-- Serve one request. The grant is what a real server would hold; note that
    `run`'s `Subsumes ε δ` obligation means a server granted only `[readsFS]`
    **cannot** dispatch `getConfigLogged` — the mismatch is a compile error, not
    a runtime check. Asserted in `Example/Negative.lean` §5. -/
def serveWith {ε δ : CapSet} (g : Eff.Grant δ) (r : EffRoute ε In Out) (i : In)
    (h : Subsumes ε δ := by decide) : IO (Except String Out) :=
  Eff.run g (r.handler i) h

/-! ## The audit gate

`#audit_no_unsafe_assume`, `#audit_no_laundering` and `#audit_no_forging` over
this namespace run in `EffectsExample/AuditorControls.lean`, which imports this
module, so they see the same declarations and still break the build. They are
not here because this module is linked into `effectstest`, and the audit
commands import `Lean` — which links the whole compiler into the executable.
-/

end EffectsExample.Handler
