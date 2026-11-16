-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Json.LeanPrettyLayout
public meta import Json.LeanPrettyLayout
public import Rfc8259.LeanBridge
public meta import Rfc8259.LeanBridge
public import Lean.Data.Json.Printer
public meta import Lean.Data.Json.Printer

public section

/-!
# `LeanPrettyLayoutDiff` — `Json.LeanPrettyLayout.render` against `Lean.Json.pretty`, at build time

`Json.LeanPrettyLayout.layout` claims to be `Lean.Json.render` over a member list,
so that every recorded file written by `Lean.Json.pretty` re-renders byte for
byte. `Std.Format.pretty` is `partial`, so that cannot be a theorem; this
library runs both printers on generated values when it is built (a default
target, imported by nothing that links: `Lean.Data.Json` is here and only
here).

**What the generator covers.** 600 values, up to five levels deep, objects of
up to five members and arrays of up to six items, strings of up to 40
characters drawn from letters, digits, space, `"`, `\`, `/`, newline,
carriage return, `'é'` and `'中'` — so lines far past the 80-column width, nested
groups that fit and do not, empty containers, and every escape both printers
write alike. Objects have distinct names in DESCENDING order: the order
`Lean.Json`'s `TreeMap` hands `Json.LeanPrettyLayout.render`, which is the order the recorded files'
writers declare (the release records and the issue store's records).

**What it does not cover, on purpose.** `\b`, `\t`, `\f` (formality-rfc8259
writes the short escape, Lean `\u00XX`: pinned below as the one difference),
and numbers (the files have none; `printNumber` and `Lean.JsonNumber` differ
on exponents).
-/

open Rfc8259 (JsonValue)

namespace LeanPrettyLayoutDiff

/-- A linear congruential step (glibc's constants): deterministic, so a
failure reproduces. -/
def step (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

def alphabet : List Char :=
  "abcdefghijklmnopqrstuvwxyzABCXYZ0123456789 \"\\/\n\réé中".toList

def genString (seed : Nat) : String × Nat := Id.run do
  let mut s := step seed
  let len := s % 41
  let mut out := ""
  for _ in [0:len] do
    s := step s
    out := out.push (alphabet.getD (s % alphabet.length) 'x')
  return (out, s)

def keys : List String :=
  ["writes", "steps", "retired", "releases", "reads", "plan", "name", "identity", "format", "channel",
   "a", "zz", "a long member name that does not fit", ""]

/-- A value of at most `fuel` levels below this one. `partial`: test-data
generation, terminating by `fuel` and by each list's length, and no theorem
mentions it. -/
partial def genValue (fuel seed : Nat) : JsonValue × Nat :=
  let s := step seed
  let k := if fuel == 0 then 2 else s % 7
  if k == 0 then (.null, s)
  else if k == 1 then (.bool (s % 2 == 0), step s)
  else if k ≤ 3 then genString s |>.map .str id
  else if k ≤ 5 then
    let rec items (n s : Nat) (acc : List JsonValue) : List JsonValue × Nat :=
      if n == 0 then (acc.reverse, s)
      else let (v, s) := genValue (fuel - 1) s; items (n - 1) s (v :: acc)
    let (vs, s) := items (step s % 7) s []
    (.arr vs, s)
  else
    let rec members (n s : Nat) (acc : List (String × JsonValue)) : List (String × JsonValue) × Nat :=
      if n == 0 then (acc, s)
      else
        let key := keys.getD (step s % keys.length) "k"
        let (v, s) := genValue (fuel - 1) (step s)
        members (n - 1) s ((key, v) :: acc)
    let (ms, s) := members (step s % 6) s []
    -- Distinct names, in descending order: `Lean.Json`'s order after `render`.
    let names := (ms.map (·.1)).eraseDups.mergeSort (fun a b => decide (b ≤ a))
    (.obj (names.filterMap fun key => (ms.find? (·.1 == key)).map fun kv => (key, kv.2)), s)

def samples : List JsonValue := Id.run do
  let mut out := []
  let mut s := 20261112
  for i in [0:600] do
    let (v, s') := genValue (i % 5 + 1) s
    out := v :: out
    s := s'
  return out

def leanPretty (v : JsonValue) : String := (JsonValue.toLean v).pretty ++ "\n"

def disagreements : List JsonValue :=
  samples.filter fun v => Json.LeanPrettyLayout.render v != leanPretty v

-- The generated values exercise both sides of every layout decision.
#guard samples.any fun v => (Json.LeanPrettyLayout.render v).length > 400
#guard samples.any fun v => match v with | .obj [] => true | _ => false
-- **Every generated value renders as `Lean.Json.pretty` renders it.**
#guard disagreements.length == 0

-- A recorded file, as it is committed (a release record of a row surface).
#guard Json.LeanPrettyLayout.render (.obj [("releases", .arr [.obj
    [ ("writes", .arr ([ "seat", "edge", "bind", "message", "ack", "status"].map .str)), ("retired", .null)
    , ("reads", .arr ([ "seat", "edge", "bind", "message", "ack", "status"].map .str))
    , ("name", .str "6d6ec766..b828b588")]]), ("format", .str "formality-row-surface/1"),
    ("channel", .str "frontdesk_log.kind")])
  == "{\"releases\":\n [{\"writes\": [\"seat\", \"edge\", \"bind\", \"message\", \"ack\", \"status\"],\n   \
\"retired\": null,\n   \"reads\": [\"seat\", \"edge\", \"bind\", \"message\", \"ack\", \"status\"],\n   \
\"name\": \"6d6ec766..b828b588\"}],\n \"format\": \"formality-row-surface/1\",\n \"channel\": \
\"frontdesk_log.kind\"}\n"

-- **The one difference, pinned**: a backspace, a tab or a form feed in a
-- string. Every other character below 0x80 renders alike.
#guard (List.range 0x80).all fun n =>
  let v := JsonValue.str (String.singleton (Char.ofNat n))
  (Json.LeanPrettyLayout.render v == leanPretty v) == !([0x08, 0x09, 0x0C].contains n)

end LeanPrettyLayoutDiff
