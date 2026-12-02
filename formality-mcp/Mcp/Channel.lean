-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Server

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime
public section
@[expose] section

/-!
# `Mcp.Channel` — Claude Code's channel notification, as a type

A *channel* (Claude Code's research preview) is a server that pushes text into
a running session: a notification the client shows the model as

    <channel source="SERVER" key="value" …>content</channel>

It is not part of MCP. What it is, measured on Claude Code 2.1.319
(2026-11-07, by reading the shipped client, `claude.exe`):

* the method is `notifications/claude/channel`, with
  `params = {content: string, meta?: {string: string}}` (a zod schema);
* the client registers its handler only when the server's `initialize`
  result declares `capabilities.experimental["claude/channel"]` (any value;
  the client tests for presence), the connection negotiated a handshake-era
  revision (not 2026-07-28: "connection negotiated a modern protocol revision
  with no unsolicited notification path"), and the session was started with
  `--dangerously-load-development-channels server:NAME` (or the server is on
  an approved allowlist). The gate (`NKt` in that build) does NOT look at the
  transport: stdio and Streamable HTTP are treated alike;
* a `meta` key not matching `^[a-zA-Z_][a-zA-Z0-9_]*$` is DROPPED with a
  warning ("dropped N meta key(s) that don't match …"), because each key
  becomes an attribute name of the `<channel>` tag.

So the key grammar is a type here (`MetaKey`): a note whose attribute would be
dropped does not exist, rather than being sent and silently thinned.

## What is not stated

That Claude Code still behaves this way is a fact about a binary, not about
a Lean term. It is re-measured by a script that drives the real client against
the real server — the differential oracle for this module, run by hand.
-/

open Rfc8259 (JsonValue)
open Rfc8259.JsonValue (Bounded)

namespace Mcp.Channel

/-- The method Claude Code listens on. -/
def method : String := "notifications/claude/channel"

/-- The experimental capability that makes Claude Code register its handler. -/
def capabilityName : String := "claude/channel"

/-- `capabilities.experimental` entry a channel server declares in `initialize`. -/
def capability : String × JsonValue := (capabilityName, .obj [])

/-- First character of an attribute name: `[a-zA-Z_]`. -/
def keyStart (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

/-- Later characters: `[a-zA-Z0-9_]`. -/
def keyChar (c : Char) : Bool := keyStart c || ('0' ≤ c && c ≤ '9')

/-- `^[a-zA-Z_][a-zA-Z0-9_]*$`, the client's regex, as a decision. -/
def validKey : List Char → Bool
  | [] => false
  | c :: cs => keyStart c && cs.all keyChar

/-- **A `meta` key the client keeps.** Literal keys are checked by `decide`. -/
structure MetaKey where
  val : String
  valid : validKey val.toList = true := by decide
  deriving DecidableEq

/-- The empty key, a hyphenated key and a key starting with a digit are not
keys: each would be an attribute the client drops. -/
example : validKey [] = false := rfl
example : validKey "message-id".toList = false := by decide
example : validKey "1st".toList = false := by decide

/-- **One channel message**: the text the model reads, and attributes.
`distinct`: an object with two members of one name is read differently by
different parsers (RFC 8259 §4: "the names within an object SHOULD be
unique"), so a note cannot have two. -/
structure Note where
  content : String
  attrs : List (MetaKey × String) := []
  distinct : (attrs.map (·.1.val)).Nodup := by decide

/-- The notification. `meta` is omitted when there are no attributes (it is
optional in the client's schema). -/
def Note.notification (n : Note) : Notification :=
  { method
    params := Bounded.obj <| [("content", Bounded.str n.content)] ++
      (if n.attrs.isEmpty then [] else
        [("meta", (Bounded.obj (n.attrs.map fun (k, v) => (k.val, Bounded.str v)) : Bounded 510))]) }

theorem Note.notification_method (n : Note) : n.notification.method = method := rfl

/-- Every attribute key a note sends is one the client keeps. -/
theorem Note.keys_kept (n : Note) : ∀ k ∈ n.attrs.map (·.1.val), validKey k.toList = true := by
  intro k hk
  obtain ⟨⟨key, _⟩, _, rfl⟩ := List.mem_map.mp hk
  exact key.valid

end Mcp.Channel
