-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Ndugueo.Deriving
import Mcp

/-!
# A demonstration server

The server the interop scripts drive with the reference Python client. Each
tool exercises one thing the protocol layer claims:

| tool | exercises |
|---|---|
| `add` | structured output: `outputSchema` derived from `Sum`, gated on the way out |
| `echo` | an `Option` argument (absent ⇒ omitted, not `null`, and not required) |
| `divide` | a tool EXECUTION error (`isError: true`), not a protocol error |
| `deploy` | MRTR: a typed elicitation (`Question Confirm`) plus sealed `requestState` |

Plus one static resource and one prompt with derived arguments.
-/

open Mcp

namespace Demo

structure AddArgs where
  a : Int
  b : Int
  deriving Ndugueo.ApiType

structure Sum where
  sum : Int
  deriving Ndugueo.ApiType

structure EchoArgs where
  text : String
  times : Option Nat
  deriving Ndugueo.ApiType

structure DivideArgs where
  numerator : Int
  denominator : Int
  deriving Ndugueo.ApiType

structure DeployArgs where
  environment : String
  deriving Ndugueo.ApiType

/-- What the user is asked before a deploy. Flat and primitive, as the spec
requires of a form — checked by `decide` in `confirmQuestion`. -/
structure Confirm where
  confirm : Bool
  reason : Option String
  deriving Ndugueo.ApiType

structure ReviewArgs where
  code : String
  language : Option String
  deriving Ndugueo.ApiType

def confirmQuestion : Question Confirm :=
  { key := "confirm_deploy", message := "Deploy now?", flat := by decide }

def add : Tool IO :=
  { In := AddArgs, returns := .structured Sum inferInstance
    name := ⟨"add", by decide⟩, title := some "Add two integers"
    description := some "Returns a + b as structured content."
    annotations := some { title := none, readOnlyHint := some true, destructiveHint := none
                          idempotentHint := some true, openWorldHint := some false }
    objectInput := rfl
    handler := fun args _ => pure (.complete (.ok (⟨args.a + args.b⟩ : Sum))) }

def echo : Tool IO :=
  { In := EchoArgs, returns := .content
    name := ⟨"echo", by decide⟩, title := none
    description := some "Echo text, optionally repeated."
    annotations := none, objectInput := rfl
    handler := fun args _ =>
      let n := args.times.getD 1
      pure (.complete (.ok [.text (String.intercalate " " (List.replicate n args.text))])) }

def divide : Tool IO :=
  { In := DivideArgs, returns := .content
    name := ⟨"divide", by decide⟩, title := none
    description := some "Integer division. Division by zero is a tool execution error."
    annotations := none, objectInput := rfl
    handler := fun args _ =>
      if args.denominator == 0 then
        pure (.complete (.failed [.text "cannot divide by zero; choose a non-zero denominator"]))
      else
        pure (.complete (.ok [.text (toString (args.numerator / args.denominator))])) }

/-- Two rounds. Round 1 asks for confirmation and parks a ticket in sealed
state. Round 2 must carry BOTH the answer and a state the dispatcher verified;
the handler never sees an unverified one. -/
def deploy : Tool IO :=
  { In := DeployArgs, returns := .content
    name := ⟨"deploy", by decide⟩, title := none
    description := some "Deploy to an environment, after asking the user to confirm."
    annotations := some { title := none, readOnlyHint := some false, destructiveHint := some true
                          idempotentHint := none, openWorldHint := none }
    objectInput := rfl
    handler := fun args call =>
      match confirmQuestion.answer? call.inputResponses, call.state with
      | .error e, _ => pure (.complete (.failed [.text s!"bad confirmation: {e}"]))
      | .ok none, _ =>
          pure (.inputRequired (.ask (.single confirmQuestion.key confirmQuestion.request)
            (some s!"ticket-for-{args.environment}")))
      | .ok (some _), none =>
          -- Answered, but the sealed ticket from round 1 is missing: ask again
          -- ("the server SHOULD respond with a new InputRequiredResult").
          pure (.inputRequired (.ask (.single confirmQuestion.key confirmQuestion.request)
            (some s!"ticket-for-{args.environment}")))
      | .ok (some (.accept c)), some ticket =>
          if c.confirm then
            pure (.complete (.ok [.text s!"deployed to {args.environment} ({ticket})"]))
          else
            pure (.complete (.failed [.text s!"not confirmed: {c.reason.getD "no reason given"}"]))
      | .ok (some .decline), some _ => pure (.complete (.failed [.text "user declined"]))
      | .ok (some .cancel), some _ => pure (.complete (.failed [.text "user cancelled"])) }

def readme : Resource IO :=
  { descriptor := { uri := "mcp://formality/readme", name := "readme", title := some "README"
                    description := some "What this server is.", mimeType := some "text/plain"
                    size := none }
    cache := { ttlMs := 60000, cacheScope := .«public» }
    read := fun _ => pure (.complete
      [.text "mcp://formality/readme" (some "text/plain") "formality-mcp demo server"]) }

def review : Prompt IO :=
  { Args := ReviewArgs, name := "review", title := some "Code review"
    description := some "Ask for a review of a code snippet."
    stringArgs := by decide
    get := fun args _ => pure (.complete
      { description := some "Code review prompt"
        messages := [{ role := .user
                       content := .text (s!"Please review this {args.language.getD "code"}:\n{args.code}") }] }) }

def server (key : Crypto.Aead.Key .aes256Gcm) : Server IO :=
  { info := { name := "formality-mcp-demo", version := "0.1.0", title := none
              description := some "formality-mcp demonstration server", websiteUrl := none }
    instructions := some "A demonstration server for formality-mcp."
    discoverCache := { ttlMs := 60000, cacheScope := .«public» }
    tools := some { tools := [add, echo, divide, deploy], uniqueNames := by decide
                    listCache := { ttlMs := 60000, cacheScope := .«public» } }
    completions := none
    resources := some { resources := [readme], uniqueUris := by decide, templates := []
                        listCache := { ttlMs := 60000, cacheScope := .«public» } }
    prompts := some { prompts := [review], uniqueNames := by decide
                      listCache := { ttlMs := 60000, cacheScope := .«public» } }
    stateSeal := aeadSeal key
    stateTtl := 300 }

end Demo

