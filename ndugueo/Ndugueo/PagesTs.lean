-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Pages
public import Rfc8259.JsonText

public section
@[expose] section

/-!
# `Ndugueo.PagesTs` — an app's page table, as the browser's TypeScript

The browser half of `Ndugueo.Pages`: from the one list of page routes, a
TypeScript module the client imports. Nothing in it is written by hand, so a
link in the client and a page on the server cannot name different paths.

What the module gives the client:

* **`PageParams`** — each page's parameters, typed (`{ key: Slug }`), and
  `PageName`, the union of page names;
* **`href(page, params)`** and **`matchPath(path)`** — this module's
  rendering of `Pages.render` and `Pages.match`, for code that is not inside
  the router (tests, the differential corpus, a `<a>` outside the app);
* **`makeRouteTree(components)`** — a TanStack Router route tree, one
  `createRoute` per page, behind a root whose `beforeLoad` refuses (TanStack's
  `notFound()`) every path `matchPath` refuses, so the client shows a page
  exactly where the server serves its shell; its path in TanStack's syntax (`/standards/$key`),
  each parameter's `params.parse` the Lean grammar (a value outside it is
  TanStack's `notFound()`), and a component REQUIRED for every page: a page
  without one is a TypeScript error. TanStack then types every `<Link to>`
  against this tree, so a link names a page of the Lean list with that page's
  parameters, and the router's history, scroll restoration, preloading and
  transitions are TanStack's own;
* **`pageHeads`** — the title and description of each page without
  parameters (the server's shell carries them on a first load; the client
  sets them on navigation).

## Two matchers, kept equal by a differential corpus

The router matches with TanStack's matcher, not with `Pages.match`. They are
different code, so they are compared: `corpus` renders a list of paths with
the Lean verdict for each (`Pages.resolve` of the patterns, page and
arguments, or none), and the client's test runs TanStack's matcher and
`matchPath` over the same list. The corpus has every page's rendering at
sample arguments, and the near misses that SPAs get wrong (a trailing slash,
upper case, an extra segment, an empty segment, percent-encoding, a parameter
outside its grammar).

What the corpus found, the first time it ran (2026-11-16): TanStack matches
case-insensitively by default (fixed by the app's `caseSensitive: true`), and
also accepts a trailing slash, `//`, a `..` segment, an extra segment below a
leaf page and percent-encoded slugs (`/standards/%72fc6749`). Those it cannot
be configured out of, so the root route's `beforeLoad` asks `matchPath` first:
the client's EFFECTIVE matcher is Lean's, and the test checks both that
(effective = Lean on every path) and that TanStack agrees with Lean on every
path Lean accepts (the parameters it hands a component are Lean's).

This is the differential-oracle method — the Lean original as the oracle, the other
implementation checked against it — not a proof: TanStack's matcher is not
in the logic. Compiling the Lean matcher to WebAssembly would make the two
ONE implementation; at ~150 KB brotli for the smallest Lean module
it is not worth it for this grammar, and is worth it only for validators whose
logic is large.
-/

namespace Ndugueo.PagesTs

open Ndugueo.Pages

/-- A TypeScript string literal (JSON's string syntax is TypeScript's). -/
def str (s : String) : String := Rfc8259.jsonText (.str s)

/-- The TypeScript type of a parameter kind's values. -/
def _root_.Ndugueo.Pages.ParamKind.tsType : ParamKind → String
  | .slug => "Slug"

/-- The function the module parses a parameter of this kind with. -/
def _root_.Ndugueo.Pages.ParamKind.tsParse : ParamKind → String
  | .slug => "parseSlug"

/-- A segment in TanStack Router's path syntax. -/
def _root_.Ndugueo.Pages.Seg.tanstack : Seg → String
  | .lit s => s.val
  | .param n _ => "$" ++ n.val

/-- A page's path in TanStack Router's syntax: `/`, `/standards/$key`. -/
def _root_.Ndugueo.Pages.Page.tanstackPath (p : Page) : String := "/" ++ "/".intercalate (p.segs.map Seg.tanstack)

/-- A page's parameters: name and kind, in order. -/
def _root_.Ndugueo.Pages.Page.params (p : Page) : List (Ident × ParamKind) :=
  p.segs.filterMap fun | .lit _ => none | .param n k => some (n, k)

/-- `{ key: Slug }`. -/
def _root_.Ndugueo.Pages.Page.paramsType (p : Page) : String :=
  match p.params with
  | [] => "Record<string, never>"
  | ps => "{ " ++ "; ".intercalate (ps.map fun (n, k) => n.val ++ ": " ++ k.tsType) ++ " }"

/-- A page's search state as TypeScript: `{ stage?: "a" | "b" }`. -/
def _root_.Ndugueo.Pages.Page.searchType (p : Page) : String :=
  match p.search with
  | [] => "Record<string, never>"
  | fs => "{ " ++ "; ".intercalate (fs.map fun f => f.name.val ++ "?: " ++
      " | ".intercalate (f.choices.map (str ·.val))) ++ " }"

/-- The function a page's search state is validated with (TanStack's
`validateSearch`): `SearchField.parse`, over the pairs `parseSearch` read. -/
def _root_.Ndugueo.Pages.Page.searchValidator (p : Page) : String :=
  "(raw: Record<string, unknown>): PageSearch[" ++ str p.name.val ++ "] => ({ " ++
  ", ".intercalate (p.search.map fun f => f.name.val ++ ": choice(raw[" ++ str f.name.val ++ "], [" ++
    ", ".intercalate (f.choices.map (str ·.val)) ++ "] as const)") ++ " })"

/-- The head of a page without parameters. -/
def _root_.Ndugueo.Pages.Page.fixedHead? (p : Page) : Option PageHead :=
  match hk : kinds p.segs with
  | [] => p.head (cast (by rw [hk]) ())
  | _ :: _ => none

/-- The TypeScript that renders a page's path from `params`. -/
def _root_.Ndugueo.Pages.Page.hrefBody (p : Page) : String :=
  match p.segs with
  | [] => str "/"
  | ss => String.join (ss.map fun
      | .lit s => str ("/" ++ s.val) ++ " + "
      | .param n _ => "\"/\" + params." ++ n.val ++ " + ") ++ "\"\""

/-- The TypeScript that matches `parts` (the path's segments) against a page. -/
def _root_.Ndugueo.Pages.Page.matchBody (p : Page) : String :=
  let n := p.segs.length
  let conds := (p.segs.zipIdx).map fun
    | (.lit s, i) => "parts[" ++ toString i ++ "] === " ++ str s.val
    | (.param _ k, i) => (match k with | .slug => "isSlug(parts[" ++ toString i ++ "])")
  let params := (p.segs.zipIdx).filterMap fun
    | (.lit _, _) => none
    | (.param nm _, i) => some (nm.val ++ ": parts[" ++ toString i ++ "] as Slug")
  "  if (parts.length === " ++ toString n ++
    String.join (conds.map (" && " ++ ·)) ++ ") return { page: " ++ str p.name.val ++
    ", params: { " ++ ", ".intercalate params ++ " } };\n"

/-- **The module.** `fingerprint` is the app's interface fingerprint
(`Ndugueo.Interface`), `header` the request header it travels in; `origin`
names the Lean value the table came from, for the header comment. -/
def module_ (table : List Page) (origin fingerprint header : String) : String :=
  "// GENERATED by Ndugueo.PagesTs from " ++ origin ++ ". Do not edit: change the Lean page table.\n" ++
  "import { createRootRoute, createRoute, notFound } from \"@tanstack/react-router\";\n" ++
  "import type { RouteComponent } from \"@tanstack/react-router\";\n\n" ++
  "/** A slug: `[a-z0-9-]+` (`Ndugueo.Pages.Slug`). */\n" ++
  "export type Slug = string & { readonly __brand: \"Slug\" };\n" ++
  "const SLUG = /^[a-z0-9-]+$/;\n" ++
  "export function isSlug(s: string | undefined): s is Slug { return s !== undefined && SLUG.test(s); }\n" ++
  "export function slug(s: string): Slug | null { return isSlug(s) ? s : null; }\n" ++
  "function parseSlug(s: string | undefined): Slug { if (isSlug(s)) return s; throw notFound(); }\n\n" ++
  "/** The app's interface fingerprint (`Ndugueo.Interface`), and the request header it is sent in. */\n" ++
  "export const interfaceFingerprint = " ++ str fingerprint ++ ";\n" ++
  "export const interfaceHeader = " ++ str header ++ ";\n\n" ++
  "export interface PageParams {\n" ++
  String.join (table.map fun p => "  " ++ p.name.val ++ ": " ++ p.paramsType ++ ";\n") ++ "}\n" ++
  "export type PageName = keyof PageParams;\n" ++
  "export type PageRef = { [K in PageName]: { page: K; params: PageParams[K] } }[PageName];\n" ++
  "export const pageNames: readonly PageName[] = [" ++ ", ".intercalate (table.map (str ·.name.val)) ++ "];\n" ++
  "export const pagePaths = {\n" ++
  String.join (table.map fun p => "  " ++ p.name.val ++ ": " ++ str p.tanstackPath ++ ",\n") ++ "} as const;\n\n" ++
  "/** The head of each page without parameters, as the server's shell sends it. */\n" ++
  "export const pageHeads: Partial<Record<PageName, { title: string; description: string }>> = {\n" ++
  String.join (table.filterMap fun p => p.fixedHead?.map fun h =>
    "  " ++ p.name.val ++ ": { title: " ++ str h.title ++ ", description: " ++ str h.description ++ " },\n") ++
  "};\n\n" ++
  "/** `Ndugueo.Pages.render`: the path of a page. */\n" ++
  "export function href<K extends PageName>(page: K, params: PageParams[K]): string {\n" ++
  "  const p = params as Record<string, string>;\n  void p;\n  switch (page) {\n" ++
  String.join (table.map fun p =>
    "    case " ++ str p.name.val ++ ": { const params = p as unknown as PageParams[" ++ str p.name.val ++
    "]; void params; return " ++ p.hrefBody ++ "; }\n") ++
  "  }\n  throw new Error(\"unknown page\");\n}\n\n" ++
  "/** `Ndugueo.Pages.match` over the table: the page a path is, or null. */\n" ++
  "export function matchPath(path: string): PageRef | null {\n" ++
  "  if (!path.startsWith(\"/\")) return null;\n" ++
  "  const rest = path.slice(1);\n" ++
  "  const parts = rest === \"\" ? [] : rest.split(\"/\");\n" ++
  String.join (table.map Page.matchBody) ++
  "  return null;\n}\n\n" ++
  "export interface PageSearch {\n" ++
  String.join (table.map fun p => "  " ++ p.name.val ++ ": " ++ p.searchType ++ ";\n") ++ "}\n\n" ++
  "function choice<T extends string>(v: unknown, cs: readonly T[]): T | undefined {\n" ++
  "  return typeof v === \"string\" && (cs as readonly string[]).includes(v) ? (v as T) : undefined;\n}\n\n" ++
  "/** `SearchField.parse` for each page: its search state from the query's pairs. */\n" ++
  "export const validateSearch = {\n" ++
  String.join (table.map fun p => "  " ++ p.name.val ++ ": " ++
    (if p.search.isEmpty then "(_raw: Record<string, unknown>): PageSearch[" ++ str p.name.val ++ "] => ({})"
     else p.searchValidator) ++ ",\n") ++ "};\n\n" ++
  "/** The router's query reader: the pairs, percent-decoded, the FIRST value of a repeated key\n" ++
  " *  (`URLSearchParams.get`, as `SearchField.read`). */\n" ++
  "export function parseSearch(search: string): Record<string, string> {\n" ++
  "  const out: Record<string, string> = {};\n" ++
  "  for (const [k, v] of new URLSearchParams(search)) if (!(k in out)) out[k] = v;\n" ++
  "  return out;\n}\n\n" ++
  "/** The router's query writer: `SearchField.print` — the state's defined values, in field order. */\n" ++
  "export function stringifySearch(search: Record<string, unknown>): string {\n" ++
  "  const p = new URLSearchParams();\n" ++
  "  for (const [k, v] of Object.entries(search)) if (typeof v === \"string\") p.append(k, v);\n" ++
  "  const s = p.toString();\n  return s === \"\" ? \"\" : \"?\" + s;\n}\n\n" ++
  "/** A component for every page, the root layout and the not-found view. */\n" ++
  "export type PageComponents = { [K in PageName]: RouteComponent } & { root: RouteComponent; notFound: RouteComponent };\n\n" ++
  "/** **The TanStack Router route tree**, one route per page of the Lean table. */\n" ++
  "export function makeRouteTree(c: PageComponents) {\n" ++
  "  // TanStack's matcher is more lenient than Lean's (a trailing slash, `//`, `..`,\n" ++
  "  // percent-decoded segments, an extra segment): the differential corpus found each.\n" ++
  "  // So every navigation passes through the Lean matcher first, and a path Lean has no\n" ++
  "  // page for is not-found here as it is 404 on the server.\n" ++
  "  const root = createRootRoute({ component: c.root, notFoundComponent: c.notFound,\n" ++
  "    beforeLoad: ({ location }) => { if (matchPath(location.pathname) === null) throw notFound(); } });\n" ++
  String.join (table.map fun p =>
    "  const " ++ p.name.val ++ " = createRoute({ getParentRoute: () => root, path: " ++ str p.tanstackPath ++
    ", component: c." ++ p.name.val ++
    (if p.search.isEmpty then "" else ", validateSearch: validateSearch." ++ p.name.val) ++
    (match p.params with
     | [] => ""
     | ps => ",\n    params: { parse: (p: Record<string, string>) => ({ " ++
        ", ".intercalate (ps.map fun (n, k) => n.val ++ ": " ++ k.tsParse ++ "(p." ++ n.val ++ ")") ++
        " }), stringify: (p: " ++ p.paramsType ++ ") => ({ " ++
        ", ".intercalate (ps.map fun (n, _) => n.val ++ ": p." ++ n.val) ++ " }) }") ++
    " });\n") ++
  "  return root.addChildren([" ++ ", ".intercalate (table.map (·.name.val)) ++ "]);\n}\n"

/-! ## The differential corpus -/

/-- The Lean verdict on one path, as JSON: `{"path", "page", "params"}` or
`{"path", "page": null}`. Only the patterns are consulted (not the heads):
that is what the client's matcher can know. -/
def verdict (table : List Page) (path : String) : Rfc8259.JsonValue :=
  let hit : Option (Page × List (List Char)) :=
    table.findSome? fun p => («match» p.segs path).map fun a => (p, pieces p.segs a)
  match hit with
  | some (p, vals) =>
    let named := (p.segs.zip vals).filterMap fun (sg, v) =>
      match sg with
      | Seg.param n _ => some (n.val, Rfc8259.JsonValue.str (String.ofList v))
      | Seg.lit _ => none
    .obj [("path", .str path), ("page", .str p.name.val), ("params", .obj named)]
  | none => .obj [("path", .str path), ("page", .null)]

/-- Sample arguments: each slug parameter at `"rfc6749"` and at `"a-1"`. -/
def samplePaths (p : Page) : List String :=
  let fill (v : String) : String :=
    "/" ++ "/".intercalate (p.segs.map fun | .lit s => s.val | .param _ _ => v)
  if p.params.isEmpty then [fill ""] else [fill "rfc6749", fill "a-1"]

/-- The near misses of a path: a trailing slash, upper case, an extra
segment, a doubled slash, an encoded character, a dot segment. -/
def nearMisses (path : String) : List String :=
  [path ++ "/", path.toUpper, path ++ "/x", "/" ++ path, path ++ "%2D", path ++ "/..", path ++ "_"]

/-- **The corpus**: every page's sample paths and their near misses, and a few
paths no page has (`extra`, the app's own besides the empty path and a
relative one), each with the Lean verdict. -/
def corpus (table : List Page) (extra : List String := []) : Rfc8259.JsonValue :=
  let paths := table.flatMap fun p => (samplePaths p).flatMap fun s => s :: nearMisses s
  let extra := ["", "x", "/nope", "/é", "/a b"] ++ extra
  .arr ((paths ++ extra).eraseDups.map (verdict table))

/-! ### The search corpus -/

/-- A query's pairs, written (the samples hold nothing that needs encoding). -/
def queryText (q : List (String × String)) : String := "&".intercalate (q.map fun (k, v) => k ++ "=" ++ v)

/-- The query samples for a page's search fields: empty, each choice, a value
outside the choices, a repeated key (first wins), an unknown key, an empty
value, the wrong case. -/
def searchSamples (fs : List SearchField) : List (List (String × String)) :=
  [] :: fs.flatMap fun f =>
    let k := f.name.val
    (f.choices.map fun c => [(k, c.val)]) ++
    [[(k, "nope")], [(k, "")], [("unknown", "1"), (k, (f.choices.head?.map (·.val)).getD "x")],
     [(k, (f.choices.head?.map (·.val.toUpper)).getD "X")]] ++
    (match f.choices with
     | a :: b :: _ => [[(k, b.val), (k, a.val)], [(k, "nope"), (k, a.val)]]
     | _ => [])

/-- **The search corpus**: for each page with search fields, each sample
query, the Lean state (`parse`) and its canonical query (`print` of it). -/
def searchCorpus (table : List Page) : Rfc8259.JsonValue :=
  .arr <| table.flatMap fun p =>
    if p.search.isEmpty then [] else
    (searchSamples p.search).map fun q =>
      let st := SearchField.parse p.search q
      .obj [("page", .str p.name.val), ("query", .str (queryText q)),
            ("parsed", .obj ((p.search.zip st).filterMap fun (f, v) => v.map fun s => (f.name.val, .str s.val))),
            ("printed", .str (queryText (SearchField.print p.search st)))]

end Ndugueo.PagesTs
