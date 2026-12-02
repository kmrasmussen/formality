#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-html's hand mutations, repeatable.
#
# Each mutation is a plausible wrong implementation; each must BREAK the build
# of the `Html` library (roots `Html` and `Html.Form`), where the theorems and
# checks that rule it out are stated. Run under a memory cap. The driver, its
# exit codes (0 / 1 survived / 2 stale / 3 duplicate label) and `retire` are
# formality-core/tool/mutation-driver.sh's; the gate runs the table's own
# `--check`.
#
# Started 2026-11-11 with the run-time import guard on `Html.Form.Derive`
# (the check is the module's `#lean_free_at_runtime`). The package's earlier
# hand-run mutations (`url_scheme`, the form page/route agreement) were
# checked by hand and are not yet transcribed here.
MUT_LIBS=(Html)
mutations() {
# `derive_form_for` runs only at compile time; until 2026-11-11 the module
# also imported `Lean` at run time, linking libLean into every executable with
# a derived form. Killed by the module's own `#lean_free_at_runtime`.
mutate "D1 Html.Form.Derive's Lean import made run-time again (libLean in every executable with a form)" \
  Html/Form/Derive.lean \
  'public meta import Lean' \
  'public import Lean' breaks
# A form refusal's text: readable, stable, and nothing of the
# client's bytes but a canonical field name. Killed by `describe_chars`
# (`describeSpec`) and `describe_owner_id`.
mutate "F1 Refusal.describe echoes a key that is not a field name" Html/Form/Core.lean \
  '  | .notAKey _ => "a key that is not a field name"' \
  "  | .notAKey k => \"key '\" ++ k ++ \"' is not a field name\"" breaks
mutate "F2 Refusal.describe's wording changed without updating the pin" Html/Form/Core.lean \
  "  | .unclaimed p => \"field '\" ++ p.wire ++ \"' is not part of this form\"" \
  "  | .unclaimed p => \"unknown field '\" ++ p.wire ++ \"'\"" breaks
# The document shell (2026-11-13): every page renders through
# `Html.Document`, whose head the author cannot write.
mutate "S1 the document head without the viewport (the first authorization page's head, until 2026-11-13)" Html/Document.lean \
  '  [charsetMeta, viewportMeta, colorSchemeMeta, H.title title, H.style Shell.style]' \
  '  [charsetMeta, colorSchemeMeta, H.title title, H.style Shell.style]' breaks:Document.render_eq
# S2 and S3 retargeted 2026-11-23: the child combinator is now IN
# the alphabet on purpose, so those two mutants no longer describe defects. What
# must still be refused is `<` in the alphabet (S2') and `>` back OUT of it
# (S5, the alphabet as it was before that date).
retire "S2 the style alphabet admits '>' (escapeText would rewrite it: the old door's bytes would no longer match)" \
  'redesigned away 2026-11-23: the child combinator is admitted on purpose — it is data in a raw text element, and legitimate CSS a producer could not write. Replaced by S2-prime (the alphabet must still refuse less-than) and S5 (greater-than must stay in).'
mutate "S2-prime the style alphabet admits '<' (a sheet can spell </style> and close the element)" \
  Html/RawText.lean \
  "    || c == ']' || c == '_' || c == '!' || c == '>'" \
  "    || c == ']' || c == '_' || c == '!' || c == '>' || c == '<'" breaks:StaticStyle.no_lt
retire "S3 a shell rule written with a child combinator" \
  'redesigned away 2026-11-23: that sheet rule now COMPILES, which is the widening the issue asked for. Html/Unrepresentable "What still compiles" carries it as a positive control, and S5 kills the regression.'
mutate "S5 the style alphabet drops '>' again (no child combinator: the corruption found on 2026-10-13)" \
  Html/RawText.lean \
  "    || c == ']' || c == '_' || c == '!' || c == '>'" \
  "    || c == ']' || c == '_' || c == '!'" breaks
# The public `join` (2026-11-23): its bytes are the parts', in the
# order and association a `++` chain writes — `join_css` refuses a reversal.
mutate "S4 StaticStyle.join writes its parts in reverse (a sheet, and a CSP hash of it, in the wrong order)" \
  Html/RawText.lean \
  '  ⟨(ss.map (fun s => s.css)).foldr (fun s acc => s ++ acc) "",' \
  '  ⟨(ss.map (fun s => s.css)).foldr (fun s acc => acc ++ s) "",' breaks:StaticStyle.join_css
# Attribute kinds and raw text elements (2026-11-14): the name
# decides what a value means, case-blind, and `<script>`/`<style>` hold only a
# constant. Each mutant re-opens a bypass; `Html.Unrepresentable`'s
# `#guard_msgs` and `Html.Theory`'s (G)/(H) refuse it.
mutate "X1 on* names are ordinary text (attr \"onclick\" userInput compiles)" Html/Core.lean \
  "  | 'o' :: 'n' :: _ => .script" \
  "  | 'o' :: 'n' :: _ => .text" breaks:attrKind_on
mutate "X2 names classified by exact spelling (attr \"HREF\" \"javascript:…\" compiles)" Html/Core.lean \
  'def asciiLower (s : String) : List Char := s.toList.map Char.toLower' \
  'def asciiLower (s : String) : List Char := s.toList' breaks:attrKind_upper
mutate "X3 the raw text list forgets style (el \"style\" [] [txt css] compiles)" Html/Core.lean \
  'def rawTextElements : List String := ["script", "style"]' \
  'def rawTextElements : List String := ["script"]' breaks:rawText_elements_refused
mutate "X4 srcdoc is ordinary text (an iframe document from data)" Html/Core.lean \
  '    else if l == "srcdoc".toList then .markup' \
  '    else if false then .markup' breaks:attrKind_upper
mutate "X5 the URL list forgets formaction (a submit button's target from a String)" Html/Core.lean \
  '  ["href", "src", "action", "formaction", "cite",' \
  '  ["href", "src", "action", "cite",' breaks
# The content model (2026-11-23): the tree builder's rules and the
# theorem that a fitting tree re-parses to itself. Each mutant is a plausible
# loosening; each is refused by an `example` or a theorem of Html.ContentModel.
mutate "C1 a div no longer closes an open p (the old accept-everything position, one rule at a time)" \
  Html/ContentModel.lean \
  '   "dir", "div", "dl", "fieldset",' \
  '   "dir", "dl", "fieldset",' breaks
mutate "C2 a td may sit outside a tr (in body the browser ignores the start tag)" \
  Html/ContentModel.lean \
  '  else if child == "td".toList || child == "th".toList then some (names ["tr"])' \
  '  else if child == "td".toList || child == "th".toList then some (names ["tr", "div"])' breaks
mutate "C3 textarea is an ordinary parent (an element child is read back as text)" \
  Html/ContentModel.lean \
  'def textOnlyParents : List Name := names ["textarea", "title", "script", "style", "option"]' \
  'def textOnlyParents : List Name := names ["title", "script", "style", "option"]' breaks
mutate "C4 an a inside an a is fine (adoption agency)" \
  Html/ContentModel.lean \
  '      && !(n == "a".toList && ctx.contains "a".toList)' \
  '      && !(n == "a".toList && false)' breaks
mutate "C5 a leading newline in pre is not a problem (the parser drops it)" \
  Html/ContentModel.lean \
  '          !dropsNewline' \
  '          true' breaks
mutate "C6 an element's children are not checked (fitsNode stops at the element)" \
  Html/ContentModel.lean \
  '        && fitsList (asciiLower t.tag.name :: ctx) [] cs' \
  '        && true' breaks:fits_node
# The indexed page (2026-11-23): the
# content model as a TYPE. Each mutant loosens one table or widens the
# subtyping, which must make an `#guard_msgs` pin in Html.UnrepresentableCategory
# start compiling.
mutate "T1 p may contain flow content (a div in a p: the browser closes the p)" \
  Html/Typed.lean \
  '   ("div", .flow), ("p", .phrasing), ("span", .phrasing), ("a", .phrasing),' \
  '   ("div", .flow), ("p", .flow), ("span", .phrasing), ("a", .phrasing),' breaks
mutate "T2 noscript may contain markup (mXSS: under scripting its children are raw text)" \
  Html/Typed.lean \
  '   ("noscript", .nothing), ("iframe", .nothing), ("xmp", .nothing),' \
  '   ("noscript", .phrasing), ("iframe", .nothing), ("xmp", .nothing),' breaks
mutate "T4 an unsound downcast from flow to phrasing (the pin for a div in a p compiles)" \
  Html/Typed.lean \
  'instance : Coe (Node .option) (Node .optionEntry) :=
  ⟨fun h => h.up .optionEntry (by decide)⟩' \
  'instance : Coe (Node .option) (Node .optionEntry) :=
  ⟨fun h => h.up .optionEntry (by decide)⟩
instance : Coe (Node .flow) (Node .phrasing) := ⟨fun h => h.up .phrasing (by decide)⟩' breaks
mutate "T5 the pin for a div-in-a-p guards a term that compiles (the block is a no-op)" \
  Html/UnrepresentableCategory.lean \
  'example : Node .flow := p [] [div [] []]' \
  'example : Node .flow := p [] []' breaks
mutate "T3 flow content may stand where phrasing is required (the unsound subtyping)" \
  Html/Typed.lean \
  '  | .option => [.optionEntry]
  | _ => []' \
  '  | .flow => [.phrasing]
  | .option => [.optionEntry]
  | _ => []' breaks
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
