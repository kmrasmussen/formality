-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import DiscardedWait.Analysis
public import Lean.Compiler.InlineAttrs

public section

/-!
# `DiscardedWait.Olean` — the analysis over a built module's `.olean`

What `fl-audit --waits` runs on each module a build produced. No environment
is built: `importModules` refuses two modules that both define `main` and
never frees what it loads (`formality-lake/Atlas/Extract.lean`), and a test
root is exactly such a module. So each module is read as data
(`Lean.readModuleDataParts`), and its own constants are walked.

The inline attributes come from the same data: the entries of the extension
`Lean.Compiler.inlineAttrs` (an `EnumAttributes InlineAttributeKind`, whose
entries are `Name × InlineAttributeKind`, `Lean/Attributes.lean`). Reading
them is a cast from `EnvExtensionEntry`, which is how Lean's own importer
reads them; it is pinned by `inlineReaderCaught`: Std's own `Async.block` must
read as inlined from the toolchain's `.olean`, or the run refuses to answer.
-/

namespace Formality.DiscardedWait

open Lean

/-- The extension the inline attributes live in. -/
def inlineExt : Name := `Lean.Compiler.inlineAttrs

private unsafe def inlinedInImpl (parts : Array ModuleData) : NameSet := Id.run do
  let mut out : NameSet := {}
  for p in parts do
    for (ext, entries) in p.entries do
      if ext == inlineExt then
        for e in entries do
          let (n, k) : Name × Compiler.InlineAttributeKind := unsafeCast e
          if k != .noinline then out := out.insert n
  return out

/-- The declarations an inline attribute (`inline`, `macro_inline`,
`always_inline`, `inline_if_reduce`) marks, in a module's data. -/
@[implemented_by inlinedInImpl]
opaque inlinedIn (parts : Array ModuleData) : NameSet

/-- A module's own constants, one per name; the private-level part (last)
wins, since it holds the bodies the exported parts may omit. -/
def constantsOf (parts : Array ModuleData) : Array ConstantInfo := Id.run do
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut order : Array Name := #[]
  for p in parts do
    for c in p.constants do
      unless seen.contains c.name do order := order.push c.name
      seen := seen.insert c.name c
  return order.filterMap seen.get?

/-- The findings in one module's data. -/
def scanParts (parts : Array ModuleData) : Array Finding :=
  let inl := inlinedIn parts
  findings (constantsOf parts) (inl.contains ·)

/-- Read a module's `.olean` — with its `.server` and `.private` parts when it
is a `module` file — as Lean saved them. -/
def readParts (olean : System.FilePath) : IO (Array ModuleData) := do
  let priv := olean.addExtension "private"
  let parts ← if ← priv.pathExists then
      readModuleDataParts #[olean, olean.addExtension "server", priv]
    else (fun x => #[x]) <$> readModuleData olean
  return parts.map (·.1)

/-- The reader sees Std's own `@[inline]` on `Std.Async.Async.block`, read from
the toolchain's `Std/Async/Basic.olean` under `sysroot`'s `lib/lean`. -/
def inlineReaderCaught (sysroot : System.FilePath) : IO Bool := do
  let f := sysroot / "lib" / "lean" / "Std" / "Async" / "Basic.olean"
  let parts ← readParts f
  return (inlinedIn parts).contains `Std.Async.Async.block

end Formality.DiscardedWait
