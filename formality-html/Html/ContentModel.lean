-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Core
public import Html.Dsl
public import Spec

public section
@[expose] section

/-
# `Html.ContentModel` — the tree the browser builds, and when it is the tree we wrote

`Html.Theory` proves that rendering cannot ADD a tag (the `<` count is the
author's). It says nothing about the tree the browser builds from the tags the
author DID write, and that is where mutation XSS lives. The HTML parser's
tree-construction stage is not a nesting machine: given `<p><div>` it closes
the `p` before the `div` starts; given `<table><tr>` it inserts a `tbody`; given
`<textarea><img src=x onerror=…></textarea>` it reads the `<img …>` as TEXT;
given `<a><a>` it runs the adoption agency algorithm. The DOM the browser holds
is then not the tree we serialised, and a sanitiser (or a template, or a
reviewer) that reasoned about OUR tree reasoned about the wrong one. The
`Html.Theory` header says so itself: "the `<` count depends only on structure"
is about our tree, not theirs. So the earlier verdict "a content model is a
well-formedness question, not a security one" (the position `Html.Core` used
to take under "WHAT THIS DOES NOT DO") was wrong, and is reversed here.

## What is stated

  * `parse : List Token → Option (List Dom)` — a MODEL of the tree builder: a
    stack machine over start/end/text tokens whose every departure from "push
    on start, pop on end" is a rule of WHATWG §13.2.6.4.7 ("in body") and the
    table/select/head insertion modes, in one function, `fixup`.
  * `wellCategorised h` — NO node of `h`, placed where it is placed, triggers
    one of those departures.
  * **`parse_render`**: for every well-categorised `h`,
    `parse (toks h) = some (shape h)` — the browser's tree IS the tree we wrote
    (adjacent text merged, empty text dropped, tag names lowercased — what a
    DOM does to ANY serialisation, not a defect).
  * **`render_eq_serialize`**: `render h` is the serialisation of `toks h`, so
    the token stream is the one the renderer writes, by theorem.
  * **`contentModelSpec`**, a `Formality.Spec`: "accepting `h` implies the
    re-parse is `h`'s tree". The counter is the position this package used to take
    — accept everything — and it is rejected by `<p><div></div></p>`, whose
    re-parse is `<p></p><div></div><p></p>`.

## What is NOT stated — the honest wall

  1. **The tokenizer.** `toks h` is the token stream the HTML tokenizer reads
     from `render h`; that is an assumption (the tokenizer's states are not
     modelled). It is a narrower one than it looks: `render_eq_serialize` ties
     the tokens to the rendered bytes, and `Html.Theory` already carries the
     escaping facts (no `<`/`>` from text, no quote from an attribute value).
     An attribute list is compared as its rendered string, i.e. the tokenizer
     is assumed to read `renderAttrs` back as exactly those attributes.
  2. **Fidelity of the rule tables to the standard.** They were written from
     the specification text (cited per rule) and checked against nothing
     executable: no html5lib or browser exists in this build environment. The
     differential test the issue asks for is NOT done. A table entry missing
     from `fixup` makes the theorem say less than it appears to, in the
     unsound direction — which is why every rule the model does not cover is
     listed under "Unmodelled" and made a `restructure` (the node is refused),
     never silently accepted.
  3. **Unmodelled, hence refused when present:** `<template>` content,
     foreign content (`svg`, `math` children), `ruby`, `frameset`, `plaintext`,
     `image`, quirks mode (the model assumes a doctype, as `renderDocument`
     writes one), formatting-element reconstruction (`<b><p>x</b></p>` cannot be
     rendered from a tree, so nothing here reaches it), and any end tag that
     does not match the open element.
  4. **Refusals are stricter than the standard** where noted (`a` inside an `a`
     through a table cell; text in a `RAWTEXT` element even when it contains no
     entity). Strict in what we produce.

TheoDD-comment-required: regression theorem added — `parse_render`, with
  `contentModelSpec` whose counter (accept-everything, the old position) is
  rejected by a concrete `<p><div>`; mutation-checked in `tool/mutations.sh`
  (entries C1–C5).
-/

namespace Html.ContentModel

/-! ## The model's vocabulary -/

/-- An element name as the parser compares it: ASCII-lowercased. -/
abbrev Name := List Char

/-- A node of the DOM the tree builder produces. A `text` is merged character
data; an `elem` has a lowercased name, its attributes as the tokenizer read
them (here: the rendered attribute string), and its children. -/
inductive Dom where
  | text (s : String)
  | elem (name : Name) (attrs : String) (kids : List Dom)
/- No `deriving`: `Repr` on a nested inductive is an `opaque` (it enters the
audit's trust surface), and `DecidableEq` has no handler for one. -/

/-- What the tokenizer hands the tree builder. -/
inductive Token where
  /-- `<name attrs>`, the name as written. -/
  | start (name : String) (attrs : String)
  /-- `</name>`. -/
  | end_ (name : String)
  /-- Character data, DECODED (serialised through `escapeText`). -/
  | text (s : String)
  /-- The body of `<script>`/`<style>`: not decoded, serialised verbatim. -/
  | rawText (s : String)
deriving DecidableEq, Repr

/-- Names from literals, for the tables below. -/
def names (xs : List String) : List Name := xs.map String.toList

/-! ## The rule tables (WHATWG §13.2.6.4.7 and the table/select/head modes) -/

/-- Start tags that "close a `p` element" if one is in button scope (§13.2.6.4.7:
`address … ul`, `h1`–`h6`, `pre`/`listing`, `form`, `table` (no-quirks), `hr`,
`xmp`, `plaintext`, and the `li`/`dd`/`dt` start tags after their own loop). -/
def pClosers : List Name := names
  ["address", "article", "aside", "blockquote", "center", "details", "dialog",
   "dir", "div", "dl", "fieldset", "figcaption", "figure", "footer", "header",
   "hgroup", "main", "menu", "nav", "ol", "p", "search", "section", "summary",
   "ul", "h1", "h2", "h3", "h4", "h5", "h6", "pre", "listing", "form", "table",
   "hr", "xmp", "plaintext", "li", "dd", "dt"]

/-- The scope markers of "has an element in button scope" (§13.2.4.2). -/
def buttonScope : List Name := names
  ["applet", "caption", "html", "table", "td", "th", "marquee", "object",
   "template", "button"]

/-- The scope markers of "has an element in scope" (button scope without
`button`). -/
def plainScope : List Name := names
  ["applet", "caption", "html", "table", "td", "th", "marquee", "object",
   "template"]

/-- The "special" category (§13.2.4.2), which stops the `li`/`dd`/`dt` loop. -/
def specialElements : List Name := names
  ["address", "applet", "area", "article", "aside", "base", "basefont",
   "bgsound", "blockquote", "body", "br", "button", "caption", "center", "col",
   "colgroup", "dd", "details", "dir", "div", "dl", "dt", "embed", "fieldset",
   "figcaption", "figure", "footer", "form", "frame", "frameset", "h1", "h2",
   "h3", "h4", "h5", "h6", "head", "header", "hgroup", "hr", "html", "iframe",
   "img", "input", "keygen", "li", "link", "listing", "main", "marquee", "menu",
   "meta", "nav", "noembed", "noframes", "noscript", "object", "ol", "p",
   "param", "plaintext", "pre", "script", "search", "section", "select",
   "source", "style", "summary", "table", "tbody", "td", "template", "textarea",
   "tfoot", "th", "thead", "title", "tr", "track", "ul", "wbr", "xmp"]

/-- Elements whose content the TOKENIZER switches state for (RCDATA: `textarea`,
`title`; RAWTEXT/script data: `style`, `script`, `xmp`, `iframe`, `noembed`,
`noframes`, `noscript` when scripting is on, `plaintext`), plus elements whose
content is a different parse altogether (`template`, foreign content). Children
of these are NOT elements in the browser's tree.

`TEXT_ONLY` ones may hold text: RCDATA decodes entities (so `escapeText` round
trips), and `script`/`style` bodies are the verbatim `RawText` ones. Every
other element here may hold NOTHING: RAWTEXT does not decode entities, so
`escapeText "a<b"` would be read back as the six bytes `a&lt;b`. -/
def textOnlyParents : List Name := names ["textarea", "title", "script", "style", "option"]

/-- Elements that hold nothing the model can represent. -/
def emptyOnlyParents : List Name := names
  ["xmp", "iframe", "noembed", "noframes", "noscript", "plaintext", "template",
   "svg", "math"]

/-- Elements the model refuses wherever they appear (see "Unmodelled"). -/
def unmodelled : List Name := names
  ["plaintext", "image", "frameset", "frame", "rb", "rt", "rp", "rtc"]

/-- Elements a child may be, per parent, where the parser's mode restricts it
(`none` = unrestricted). Table modes: §13.2.6.4.9–4.14; select: §13.2.6.4.16;
head: §13.2.6.4.4; html: §13.2.6.4.3. Text is refused in all of them: a table
element with text in it is foster-parented, `html`/`head` with text open a
`body`. -/
def allowedKids (parent : Name) : Option (List Name) :=
  if parent == "html".toList then some (names ["head", "body"])
  else if parent == "head".toList then
    some (names ["title", "meta", "link", "style", "script", "base"])
  else if parent == "table".toList then
    some (names ["caption", "colgroup", "thead", "tbody", "tfoot", "script"])
  else if parent == "thead".toList || parent == "tbody".toList
      || parent == "tfoot".toList then some (names ["tr", "script"])
  else if parent == "tr".toList then some (names ["td", "th", "script"])
  else if parent == "colgroup".toList then some (names ["col"])
  else if parent == "select".toList then some (names ["option", "optgroup", "script"])
  else if parent == "optgroup".toList then some (names ["option"])
  else none

/-- Elements that only exist under particular parents; elsewhere the tree
builder IGNORES the start tag (in body: `caption col colgroup frame head tbody
td tfoot th thead tr`) or restructures. -/
def requiredParent (child : Name) : Option (List Name) :=
  if child == "caption".toList || child == "colgroup".toList
      || child == "thead".toList || child == "tbody".toList
      || child == "tfoot".toList then some (names ["table"])
  else if child == "tr".toList then some (names ["thead", "tbody", "tfoot"])
  else if child == "td".toList || child == "th".toList then some (names ["tr"])
  else if child == "col".toList then some (names ["colgroup"])
  else if child == "optgroup".toList then some (names ["select"])
  else if child == "option".toList then some (names ["select", "optgroup", "datalist"])
  else none

/-- A node being placed: character data, or an element start tag. -/
inductive Child where
  | text (s : String)
  | elem (n : Name)

/-- What the tree builder does when `c` arrives. -/
inductive Fixup where
  /-- Nothing: the node becomes a child of the current node, as written. -/
  | ok
  /-- Close open elements through the innermost open `n` first (an implied end
  tag), then place the node again. -/
  | close (n : Name)
  /-- The tree is rebuilt around the node (foster parenting, an implied
  `tbody`, adoption agency, a start tag ignored, a tokenizer state change)
  or the model does not cover the case. -/
  | restructure
deriving DecidableEq, Repr

/-- `target` is open, with no scope marker (from `breakers`) between it and the
current node (§13.2.4.2). `ctx` is innermost first. -/
def inScope (breakers : List Name) (target : Name) : List Name → Bool
  | [] => false
  | n :: rest =>
      if n == target then true
      else if breakers.contains n then false
      else inScope breakers target rest

/-- The `li`/`dd`/`dt` start-tag loop (§13.2.6.4.7): walking down the stack, the
first open element in `accept` is closed through; a "special" element other
than `address`, `div`, `p` ends the walk with nothing to close. -/
def listItemTarget (accept : List Name) : List Name → Option Name
  | [] => none
  | n :: rest =>
      if accept.contains n then some n
      else if specialElements.contains n && !(names ["address", "div", "p"]).contains n
        then none
      else listItemTarget accept rest

/-- **The content model proper: what may be a child of the current node.**
Parent-local and therefore CONTEXT-FREE beyond the parent's name — which is
what lets `Html.Category` prove it for a whole page from the category table
(`Category.catTable_refines`). The rules that depend on the preceding siblings
(document order) and on the ancestors (a-in-a, the adoption agency) are
`orderOk` and `ancestorOk`. -/
def shapeOk (ctx : List Name) : Child → Bool
  | .text _ =>
      match ctx with
      | [] => true
      | parent :: _ =>
          (match allowedKids parent with
           | some _ => false
           | none => !emptyOnlyParents.contains parent)
  | .elem n =>
      !unmodelled.contains n
        && (match ctx with
            | [] => !(requiredParent n).isSome
            | parent :: _ =>
                -- the tokenizer, not the tree builder, reads these parents' content
                !(textOnlyParents.contains parent) && !(emptyOnlyParents.contains parent)
                && (match allowedKids parent with
                    | some ok => ok.contains n
                    | none => true)
                && (match requiredParent n with
                    | some ps => ps.contains parent
                    | none => true))

/-- **Document order**: the rules that read the preceding siblings — a leading
newline directly in `pre`/`listing`/`textarea` is dropped (§13.2.6.4.7), and
`head` must precede `body` inside `html` (§13.2.6.4.3). -/
def orderOk (ctx : List Name) (pre : List Dom) : Child → Bool
  | .text s =>
      match ctx with
      | [] => true
      | parent :: _ =>
          -- a leading newline directly in `pre`/`listing`/`textarea` is dropped
          let dropsNewline :=
            (parent == "pre".toList || parent == "listing".toList
              || parent == "textarea".toList) && pre.isEmpty
              && s.toList.head? == some '\n'
          !dropsNewline
  | .elem n =>
      match ctx with
      | [] => n != "head".toList && n != "body".toList
      | parent :: _ =>
          (n != "head".toList || (parent == "html".toList && pre.isEmpty))
          && (n != "body".toList
              || (parent == "html".toList
                  && (match pre with
                      | [.elem h _ _] => h == "head".toList
                      | _ => false)))

/-- **The ancestors**: the rules a parent does not decide — `html` only at the
root, and the start tags that trigger the adoption agency (`a`, `form`, `nobr`). -/
def ancestorOk (ctx : List Name) : Child → Bool
  | .text _ => true
  | .elem n =>
      (n != "html".toList || ctx.isEmpty)
      && !(n == "a".toList && ctx.contains "a".toList)
      && !(n == "form".toList && ctx.contains "form".toList)
      && !(n == "nobr".toList && ctx.contains "nobr".toList)

/-- Whether the current node and the preceding siblings allow `c` there with no
restructuring: the content model, then document order, then the ancestors. -/
def placementOk (ctx : List Name) (pre : List Dom) : Child → Bool
  | c => shapeOk ctx c && orderOk ctx pre c && ancestorOk ctx c

/-- **The one function that says what the tree builder does with a node.**
Order follows §13.2.6.4.7: placement first (modes that restructure), then the
implied end tags, each a start-tag rule. -/
def fixup (ctx : List Name) (pre : List Dom) (c : Child) : Fixup :=
  if !placementOk ctx pre c then .restructure
  else
    match c with
    | .text _ => .ok
    | .elem n =>
        if n == "li".toList && (listItemTarget [n] ctx).isSome then
          match listItemTarget [n] ctx with
          | some t => .close t
          | none => .ok
        else if (n == "dd".toList || n == "dt".toList)
            && (listItemTarget (names ["dd", "dt"]) ctx).isSome then
          match listItemTarget (names ["dd", "dt"]) ctx with
          | some t => .close t
          | none => .ok
        else if pClosers.contains n && inScope buttonScope "p".toList ctx then
          .close "p".toList
        else if (names ["h1", "h2", "h3", "h4", "h5", "h6"]).contains n
            && (match ctx with
                | top :: _ => (names ["h1", "h2", "h3", "h4", "h5", "h6"]).contains top
                | [] => false) then
          match ctx with
          | top :: _ => .close top
          | [] => .ok
        else if n == "button".toList && inScope plainScope "button".toList ctx then
          .close "button".toList
        else .ok

/-! ## The stack machine -/

/-- An open element. `kids` is LAST FIRST. -/
structure Frame where
  name : Name
  attrs : String
  kids : List Dom

/-- The builder's state: the stack of open elements (innermost first) and the
document's top-level nodes (last first). -/
structure St where
  stack : List Frame
  root : List Dom

def St.ctx (s : St) : List Name := s.stack.map (·.name)

/-- The current node's children so far, last first. -/
def St.kids (s : St) : List Dom :=
  match s.stack with
  | [] => s.root
  | f :: _ => f.kids

def St.setKids (s : St) (k : List Dom) : St :=
  match s.stack with
  | [] => { s with root := k }
  | f :: r => { s with stack := { f with kids := k } :: r }

def St.attach (s : St) (d : Dom) : St := s.setKids (d :: s.kids)

/-- DOM "insert a character": merge into a preceding text node. -/
def addText (acc : List Dom) (str : String) : List Dom :=
  match acc with
  | .text s0 :: r => .text (s0 ++ str) :: r
  | _ => .text str :: acc

/-- Pop the current node into its parent. -/
def St.pop (s : St) : Option St :=
  match s.stack with
  | [] => none
  | f :: r => some (St.attach { s with stack := r } (.elem f.name f.attrs f.kids.reverse))

/-- Pop until a frame named `n` has been popped (`fuel` bounds the walk). -/
def St.popThrough : Nat → St → Name → Option St
  | 0, _, _ => none
  | fuel + 1, s, n =>
      match s.stack with
      | [] => none
      | f :: _ =>
          (s.pop).bind fun s' => if f.name == n then some s' else s'.popThrough fuel n

/-- Settle a node's placement: apply implied end tags until none applies. -/
def place : Nat → St → Child → Option St
  | 0, _, _ => none
  | fuel + 1, s, c =>
      match fixup s.ctx s.kids c with
      | .ok => some s
      | .restructure => none
      | .close n =>
          (s.popThrough (s.stack.length) n).bind fun s' => place fuel s' c

/-- `n` is a void element name (§13.1.2). -/
def isVoidName (n : Name) : Bool := voidElements.any (·.toList == n)

/-- One token. `none` = the model does not cover what the browser does. -/
def feed (s : St) : Token → Option St
  | .text str | .rawText str =>
      (place (s.stack.length + 1) s (.text str)).map fun s' => s'.setKids (addText s'.kids str)
  | .start nm attrs =>
      let n := asciiLower nm
      (place (s.stack.length + 1) s (.elem n)).map fun s' =>
        if isVoidName n then s'.attach (.elem n attrs [])
        else { s' with stack := ⟨n, attrs, []⟩ :: s'.stack }
  | .end_ nm =>
      let n := asciiLower nm
      let mismatch : Option St :=
        -- `</p>` with no `p` in button scope inserts an empty `p`
        if n == "p".toList && !inScope buttonScope "p".toList s.ctx
        then some (s.attach (.elem n "" [])) else none
      match s.stack with
      | f :: _ => if f.name == n then s.pop else mismatch
      | [] => mismatch

def feedAll : St → List Token → Option St
  | s, [] => some s
  | s, t :: ts => (feed s t).bind fun s' => feedAll s' ts

/-- The browser's tree for a token stream: `none` if the model does not cover
it or an element is left open. -/
def parse (ts : List Token) : Option (List Dom) :=
  (feedAll ⟨[], []⟩ ts).bind fun s => if s.stack.isEmpty then some s.root.reverse else none

/-! ## From `Html` to tokens and to the intended tree -/

mutual

/-- The token stream of `render h`. -/
def toks : Html → List Token
  | .text s => if s = "" then [] else [.text s]
  | .element t as cs _ _ =>
      Token.start t.tag.name (renderAttrs as) :: toksList cs ++ [Token.end_ t.tag.name]
  | .void t as _ => [Token.start t.tag.name (renderAttrs as)]
  | .rawText (.script as b) =>
      Token.start "script" (renderAttrs as)
        :: (if b.source = "" then [] else [Token.rawText b.source]) ++ [Token.end_ "script"]
  | .rawText (.style as b) =>
      Token.start "style" (renderAttrs as)
        :: (if b.css = "" then [] else [Token.rawText b.css]) ++ [Token.end_ "style"]
  | .seq ns => toksList ns

def toksList : List Html → List Token
  | [] => []
  | h :: hs => toks h ++ toksList hs

end

/-- A token's bytes. -/
def Token.str : Token → String
  | .start n a => "<" ++ n ++ a ++ ">"
  | .end_ n => "</" ++ n ++ ">"
  | .text s => escapeText s
  | .rawText s => s

def serialize : List Token → String
  | [] => ""
  | t :: ts => t.str ++ serialize ts

theorem serialize_append (a b : List Token) :
    serialize (a ++ b) = serialize a ++ serialize b := by
  induction a with
  | nil => simp [serialize]
  | cons t ts ih => simp [serialize, ih, String.append_assoc]

mutual

/-- The intended tree: what `h` says, in DOM normal form. `acc` is the
siblings already placed, LAST FIRST. Total, and independent of `parse`. -/
def shapeNode (acc : List Dom) : Html → List Dom
  | .text s => if s = "" then acc else addText acc s
  | .element t as cs _ _ =>
      .elem (asciiLower t.tag.name) (renderAttrs as) (shapeList [] cs).reverse :: acc
  | .void t as _ => .elem (asciiLower t.tag.name) (renderAttrs as) [] :: acc
  | .rawText (.script as b) =>
      .elem "script".toList (renderAttrs as)
        (if b.source = "" then [] else [.text b.source]) :: acc
  | .rawText (.style as b) =>
      .elem "style".toList (renderAttrs as)
        (if b.css = "" then [] else [.text b.css]) :: acc
  | .seq ns => shapeList acc ns

def shapeList (acc : List Dom) : List Html → List Dom
  | [] => acc
  | h :: hs => shapeList (shapeNode acc h) hs

end

/-- The tree `h` is meant to be. -/
def shape (h : Html) : List Dom := (shapeNode [] h).reverse

mutual

/-- **No node of `h`, placed where it is, makes the tree builder do anything
but append it.** `ctx`/`pre`: the open elements (innermost first) and the
siblings so far (last first), kept in step with `shapeNode`. -/
def fitsNode (ctx : List Name) (pre : List Dom) : Html → Bool
  | .text s => s == "" || fixup ctx pre (.text s) == .ok
  | .element t _ cs _ _ =>
      fixup ctx pre (.elem (asciiLower t.tag.name)) == .ok
        && fitsList (asciiLower t.tag.name :: ctx) [] cs
  | .void t _ _ => fixup ctx pre (.elem (asciiLower t.tag.name)) == .ok
  | .rawText (.script _ b) =>
      fixup ctx pre (.elem "script".toList) == .ok
        && (b.source == "" || fixup ("script".toList :: ctx) [] (.text b.source) == .ok)
  | .rawText (.style _ b) =>
      fixup ctx pre (.elem "style".toList) == .ok
        && (b.css == "" || fixup ("style".toList :: ctx) [] (.text b.css) == .ok)
  | .seq ns => fitsList ctx pre ns

def fitsList (ctx : List Name) (pre : List Dom) : List Html → Bool
  | [] => true
  | h :: hs => fitsNode ctx pre h && fitsList ctx (shapeNode pre h) hs

end

/-- `h`, as a document or fragment root, is well categorised. -/
def wellCategorised (h : Html) : Bool := fitsNode [] [] h

/-! ## The theorems -/

theorem escapeText_empty : escapeText "" = "" := by
  first | rfl | decide | simp [escapeText]

/-! ### The token stream is what the renderer writes -/

mutual
theorem render_eq_serialize : ∀ h : Html, render h = serialize (toks h)
  | .text s => by
      by_cases hs : s = ""
      · subst hs; simp [render, toks, serialize, escapeText_empty]
      · simp [render, toks, hs, serialize, Token.str, String.append_empty]
  | .element t as cs _ _ => by
      have ih := render_list_eq_serialize cs
      simp [render, toks, serialize_append, ih, serialize, Token.str, String.append_assoc]
  | .void t as _ => by
      simp [render, toks, serialize, Token.str, String.append_empty]
  | .rawText (.script as b) => by
      by_cases hb : b.source = ""
      · simp [render, RawText.render, toks, hb, serialize, Token.str, String.append_assoc]
      · simp [render, RawText.render, toks, hb, serialize, Token.str, String.append_assoc]
  | .rawText (.style as b) => by
      by_cases hb : b.css = ""
      · simp [render, RawText.render, toks, hb, serialize, Token.str, String.append_assoc]
      · simp [render, RawText.render, toks, hb, serialize, Token.str, String.append_assoc]
  | .seq ns => by
      have ih := render_list_eq_serialize ns
      simp [render, toks, ih]

theorem render_list_eq_serialize : ∀ hs : List Html, renderList hs = serialize (toksList hs)
  | [] => by simp [renderList, toksList, serialize]
  | h :: hs => by
      have i1 := render_eq_serialize h
      have i2 := render_list_eq_serialize hs
      simp [renderList, toksList, serialize_append, i1, i2]
end

/-! ### The builder on a fitting stream -/

theorem feedAll_append (a b : List Token) (s : St) :
    feedAll s (a ++ b) = (feedAll s a).bind fun s' => feedAll s' b := by
  induction a generalizing s with
  | nil => simp [feedAll]
  | cons t ts ih =>
      simp only [List.cons_append, feedAll]
      cases feed s t <;> simp [ih]

theorem St.kids_setKids (s : St) (k : List Dom) : (s.setKids k).kids = k := by
  unfold St.setKids St.kids
  cases hs : s.stack <;> simp

theorem St.ctx_setKids (s : St) (k : List Dom) : (s.setKids k).ctx = s.ctx := by
  unfold St.setKids St.ctx
  cases hs : s.stack <;> simp

theorem St.setKids_kids (s : St) : s.setKids s.kids = s := by
  unfold St.setKids St.kids
  cases s with
  | mk stack root => cases stack <;> simp

theorem St.setKids_setKids (s : St) (k k' : List Dom) :
    (s.setKids k).setKids k' = s.setKids k' := by
  unfold St.setKids
  cases hs : s.stack <;> simp

theorem place_ok (s : St) (c : Child) (n : Nat) (h : fixup s.ctx s.kids c = .ok) :
    place (n + 1) s c = some s := by
  simp [place, h]

theorem fixup_ok_of_beq {ctx : List Name} {pre : List Dom} {c : Child}
    (h : (fixup ctx pre c == .ok) = true) : fixup ctx pre c = .ok := by
  simpa using h

theorem isVoidName_false {t : ElementTag} (h : t.void = false) :
    isVoidName (asciiLower t.tag.name) = false := h

theorem isVoidName_true {t : ElementTag} (h : t.void = true) :
    isVoidName (asciiLower t.tag.name) = true := h

theorem isVoidName_script : isVoidName "script".toList = false := by decide
theorem isVoidName_style : isVoidName "style".toList = false := by decide
theorem asciiLower_script : asciiLower "script" = "script".toList := by decide
theorem asciiLower_style : asciiLower "style" = "style".toList := by decide

theorem feed_text (s : St) (str : String) (h : fixup s.ctx s.kids (.text str) = .ok) :
    feed s (.text str) = some (s.setKids (addText s.kids str)) := by
  simp [feed, place_ok s _ _ h]

theorem feed_rawText (s : St) (str : String) (h : fixup s.ctx s.kids (.text str) = .ok) :
    feed s (.rawText str) = some (s.setKids (addText s.kids str)) := by
  simp [feed, place_ok s _ _ h]

/-- A non-void start tag the builder lets through opens a frame. -/
theorem feed_open (s : St) (nm a : String)
    (hok : fixup s.ctx s.kids (.elem (asciiLower nm)) = .ok)
    (hv : isVoidName (asciiLower nm) = false) :
    feed s (.start nm a) = some { s with stack := ⟨asciiLower nm, a, []⟩ :: s.stack } := by
  simp [feed, place_ok s _ _ hok, hv]

/-- The matching end tag pops it into its parent: an append. -/
theorem feed_close (s : St) (nm a : String) (K : List Dom) :
    feed { s with stack := ⟨asciiLower nm, a, K⟩ :: s.stack } (.end_ nm)
      = some (s.setKids (.elem (asciiLower nm) a K.reverse :: s.kids)) := by
  cases s with
  | mk stack root =>
      cases stack <;> simp [feed, St.pop, St.attach, St.setKids, St.kids]

theorem setKids_push (s : St) (n : Name) (a : String) (K : List Dom) :
    ({ s with stack := ⟨n, a, []⟩ :: s.stack } : St).setKids K
      = { s with stack := ⟨n, a, K⟩ :: s.stack } := rfl

/-- A `<script>`/`<style>` element, whole. -/
theorem raw_node (s : St) (nm a body : String) (n : Name) (hn : asciiLower nm = n)
    (hv : isVoidName n = false)
    (h1 : fixup s.ctx s.kids (.elem n) = .ok)
    (h2 : body = "" ∨ fixup (n :: s.ctx) [] (.text body) = .ok) :
    feedAll s ((Token.start nm a :: (if body = "" then [] else [Token.rawText body]) )
        ++ [Token.end_ nm])
      = some (s.setKids (.elem n a (if body = "" then [] else [.text body]) :: s.kids)) := by
  subst hn
  have o := feed_open s nm a h1 hv
  by_cases hb : body = ""
  · simp [hb, feedAll, o, feed_close]
  · have h2' : fixup (asciiLower nm :: s.ctx) [] (.text body) = .ok := by
      rcases h2 with h | h
      · exact absurd h hb
      · exact h
    have hr : feed { s with stack := ⟨asciiLower nm, a, []⟩ :: s.stack } (.rawText body)
        = some { s with stack := ⟨asciiLower nm, a, addText [] body⟩ :: s.stack } :=
      feed_rawText _ _ h2'
    simp [hb, feedAll, o, hr, feed_close, addText]

mutual
/-- **Soundness of the content model.** From any state whose open elements and
current children are what `fitsNode` was asked about, the token stream of `h` is
consumed with NO implied end tag and NO restructuring, and lands exactly where
`shapeNode` says. -/
theorem fits_node : ∀ (h : Html) (s : St),
    fitsNode s.ctx s.kids h = true →
    feedAll s (toks h) = some (s.setKids (shapeNode s.kids h))
  | .text str, s, hf => by
      by_cases hs : str = ""
      · subst hs
        simp [toks, shapeNode, feedAll, St.setKids_kids]
      · have hok : fixup s.ctx s.kids (.text str) = .ok := by
          simpa [fitsNode, hs] using hf
        simp [toks, shapeNode, hs, feedAll, feed_text s str hok]
  | .element t as cs hv hr, s, hf => by
      simp only [fitsNode, Bool.and_eq_true] at hf
      obtain ⟨hp, hc⟩ := hf
      have o := feed_open s t.tag.name (renderAttrs as) (fixup_ok_of_beq hp)
        (isVoidName_false hv)
      have ih : feedAll { s with stack := ⟨asciiLower t.tag.name, renderAttrs as, []⟩ :: s.stack }
          (toksList cs) = some (({ s with stack := ⟨asciiLower t.tag.name, renderAttrs as, []⟩
            :: s.stack } : St).setKids (shapeList [] cs)) :=
        fits_list cs _ hc
      have e : toks (.element t as cs hv hr) = Token.start t.tag.name (renderAttrs as)
          :: (toksList cs ++ [Token.end_ t.tag.name]) := by simp [toks]
      simp only [e, feedAll, o, Option.bind_some, feedAll_append, ih, setKids_push, feed_close,
        shapeNode]
  | .void t as hv, s, hf => by
      have hok := fixup_ok_of_beq hf
      have hvd := isVoidName_true hv
      simp [toks, shapeNode, feedAll, feed, place_ok s _ _ hok, hvd, St.attach]
  | .rawText (.script as b), s, hf => by
      simp only [fitsNode, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hf
      obtain ⟨hp, hb⟩ := hf
      have := raw_node s "script" (renderAttrs as) b.source "script".toList asciiLower_script
        isVoidName_script (fixup_ok_of_beq (by simpa using hp))
        (hb.elim (fun h => Or.inl h) (fun h => Or.inr (by simpa using h)))
      simpa [toks, shapeNode] using this
  | .rawText (.style as b), s, hf => by
      simp only [fitsNode, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hf
      obtain ⟨hp, hb⟩ := hf
      have := raw_node s "style" (renderAttrs as) b.css "style".toList asciiLower_style
        isVoidName_style (fixup_ok_of_beq (by simpa using hp))
        (hb.elim (fun h => Or.inl h) (fun h => Or.inr (by simpa using h)))
      simpa [toks, shapeNode] using this
  | .seq ns, s, hf => by
      simpa [toks, shapeNode, fitsNode] using fits_list ns s hf

theorem fits_list : ∀ (hs : List Html) (s : St),
    fitsList s.ctx s.kids hs = true →
    feedAll s (toksList hs) = some (s.setKids (shapeList s.kids hs))
  | [], s, _ => by simp [toksList, shapeList, feedAll, St.setKids_kids]
  | h :: hs, s, hf => by
      simp only [fitsList, Bool.and_eq_true] at hf
      obtain ⟨h1, h2⟩ := hf
      have ih := fits_list hs (s.setKids (shapeNode s.kids h))
        (by simpa [St.ctx_setKids, St.kids_setKids] using h2)
      rw [toksList, feedAll_append, fits_node h s h1]
      simp only [Option.bind_some, shapeList]
      rw [ih]
      simp [St.setKids_setKids, St.kids_setKids]
end

/-- **THE THEOREM. The browser's tree is the tree we wrote.** For every
well-categorised `h`, the model of the tree builder, fed the token stream of
`render h` (`render_eq_serialize`), builds exactly `shape h`: no implied end
tag, no foster parenting, no restructuring. Relative to the model and to the
tokenizer assumption in the module header. -/
theorem parse_render (h : Html) (hf : wellCategorised h = true) :
    parse (toks h) = some (shape h) := by
  have := fits_node h ⟨[], []⟩ hf
  simp [parse, this, St.setKids, St.kids, shape]

/-! ## The `Spec`: acceptance must imply a faithful re-parse

The property is over IMPLEMENTATIONS of an acceptance test. The counter is the
position this package used to take — "a content model is not security", i.e. accept
every tree — and `<p><div></div></p>` rejects it: the browser reads that as
`<p></p><div></div><p></p>`. -/

/-- A categoriser: which trees are admitted to rendering. -/
def Acceptor : Type := Html → Bool

/-- Everything admitted re-parses to the tree that was written. -/
def reparsesFaithfully (acc : Acceptor) : Prop :=
  ∀ h, acc h = true → parse (toks h) = some (shape h)

/-- The plausible wrong one: no content model. -/
def acceptEverything : Acceptor := fun _ => true

def pDiv : Html := H.p [] [H.div [] []]

/-- What the browser builds from `<p><div></div></p>`: the `p` is closed by the
`div`, and the stray `</p>` makes an empty `p`. -/
theorem pDiv_reparse :
    parse (toks pDiv) = some [.elem "p".toList "" [], .elem "div".toList "" [],
      .elem "p".toList "" []] := by
  first | rfl | decide

theorem pDiv_shape :
    shape pDiv = [.elem "p".toList "" [.elem "div".toList "" []]] := by
  first | rfl | decide

def contentModelSpec : Formality.Spec Acceptor where
  prop := reparsesFaithfully
  impl := wellCategorised
  satisfies := parse_render
  counter := acceptEverything
  rejects := by
    intro h
    have := h pDiv rfl
    rw [pDiv_reparse, pDiv_shape] at this
    simp at this

/-! ## Examples: each rule family, refusing and (as positive controls) admitting

A table of what the model says, so a rule loosened by mistake is a failing
`example`. Each `false` is a tree whose browser DOM is not the tree written. -/

private def x : Html := .text "x"

-- implied end tags (§13.2.6.4.7)
example : wellCategorised (H.p [] [H.div [] []]) = false := by first | decide | rfl
example : wellCategorised (H.p [] [H.span [] [H.div [] []]]) = false := by first | decide | rfl
example : wellCategorised (H.ul [] [H.li [] [H.li [] []]]) = false := by first | decide | rfl
example : wellCategorised (H.h1 [] [H.h2 [] []]) = false := by first | decide | rfl
example : wellCategorised (H.p [] [H.voidEl "hr" []]) = false := by first | decide | rfl
-- table structure
example : wellCategorised (H.table [] [H.tr [] []]) = false := by first | decide | rfl
example : wellCategorised (H.table [] [x]) = false := by first | decide | rfl
example : wellCategorised (H.div [] [H.td [] []]) = false := by first | decide | rfl
-- the tokenizer, not the tree builder, reads these
example : wellCategorised (H.el "textarea" [] [H.span [] []]) = false := by first | decide | rfl
example : wellCategorised (H.el "noscript" [] [x]) = false := by first | decide | rfl
-- ignored / adoption-agency start tags
example : wellCategorised (H.el "a" [] [H.el "a" [] []]) = false := by first | decide | rfl
example : wellCategorised (H.el "form" [] [H.div [] [H.el "form" [] []]]) = false := by
  first | decide | rfl
-- a dropped leading newline
example : wellCategorised (H.pre [] [.text "\nx"]) = false := by first | decide | rfl

-- positive controls
example : wellCategorised (H.div [] [H.p [] [x], H.p [] [H.span [] [x]]]) = true := by
  first | decide | rfl
example : wellCategorised (H.ul [] [H.li [] [x], H.li [] [H.ul [] [H.li [] [x]]]]) = true := by
  first | decide | rfl
example : wellCategorised
    (H.table [] [H.el "tbody" [] [H.tr [] [H.td [] [H.p [] [x]]]]]) = true := by
  first | decide | rfl
example : wellCategorised (H.pre [] [.text "x\n"]) = true := by first | decide | rfl
example : wellCategorised
    (H.html [] [H.head [H.title "t"], H.body [] [H.div [] [x]]]) = true := by
  first | decide | rfl
-- and one that really changes: `<table><tr>` gets a `tbody`, which we refused
example : (parse (toks (H.table [] [H.tr [] []]))).isNone = true := by first | decide | rfl

/-! ## The type: a page that has been checked

`Categorised` is the subtype a renderer entry point can ask for. The check is a
decision procedure, so a site that builds its pages from runtime data gets an
`Option`, and a literal page is checked by `decide`. It is a subtype and not a
change to `Html` itself: whether `Html` should carry the content model in its
own type is an open design question this module does not decide. -/

/-- An `Html` whose browser tree is its own tree. -/
def Categorised : Type := { h : Html // wellCategorised h = true }

def Categorised.mk? (h : Html) : Option Categorised :=
  if hh : wellCategorised h = true then some ⟨h, hh⟩ else none

/-- Every categorised page re-parses to itself. -/
theorem Categorised.reparse (c : Categorised) :
    parse (toks c.val) = some (shape c.val) := parse_render c.val c.property

/-- The rendered bytes of a categorised page. -/
def Categorised.render (c : Categorised) : String := Html.render c.val

end Html.ContentModel

#print axioms Html.ContentModel.parse_render
#print axioms Html.ContentModel.contentModelSpec
