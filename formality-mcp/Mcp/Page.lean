-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Spec

public section
@[expose] section

/-!
# `Mcp.Page` — a paginated **list result**, as a tool serves one

MCP paginates its list operations (`tools/list`, `resources/list`,
`prompts/list`) with a `cursor` request parameter and a `nextCursor` result
member: "The **cursor** is an opaque string token"; "Clients **SHOULD**: Treat a
missing `nextCursor` as the end of results"; "Clients **MUST** treat cursors as
opaque tokens: … Don't make any determination based on cursor value other than
whether a non-null value was provided (e.g. an empty string is a valid cursor
and thus **MUST NOT** be treated as the end of results)".

`Mcp.ClientListing` is the **client** half of that, proved against any server,
and owns the two wire names (`cursor` in, `nextCursor` out: `cursorKey`,
`nextCursorKey`). This is the **server** half: a page of *any* list over the
same convention, so a tool whose result is a list (an application's
`list_cards` and `get_subtree`) is read with the client loop this tree already
proves — and the rule "the pages are the listing" is stated once here instead
of once per tool. A tool's result type carries the cursor under the client's
name; that the two cannot drift is pinned where both are visible (the
application's `pagingSuite`).

## The cursor is the last element, not a position

A cursor here is the **key of the last element the page served**. Following it
is "the elements after that one", found in the listing *recomputed at that
request*. Two consequences, and the second is why this and not an offset:

* a client that has read a page and then creates a card does not have the rest
  of the listing re-cut underneath it: **inserting a card anywhere does not
  repeat one the client has already seen** — the new card is simply not served
  by this pass if it sorts before the cursor. An offset cursor would shift every
  later page by one and serve a card twice. `chain_flatten` is the statement,
  for a listing that does not change at all.
* what a cursor cannot survive is the element it names going away, or being
  filtered out: `page` then refuses (`PageError.unknownCursor`) rather than
  guessing where to continue, and the caller re-lists. A listing is not a
  snapshot, and `PageError.describe` says so.

A cursor is a listing's own element key, so it is *also* a plain "continue after
this one" request — a client may page from any element it already knows.

## What is proved, and what is not

Proved, for every list whose keys are distinct: `chain_flatten` (following the
minted cursors yields the listing, in order, exactly once), `chain_keys` (no
element twice — the corollary), `chainOf_length_le` (no page longer than
`limit`), `after?_next` (the next cursor is exactly where the page stopped),
`page_items` (a page serves a contiguous run), and `pagingSpec`, whose `counter`
is the server that serves the first page and mints no cursor — the shape of the
bug this module exists to prevent.

Not proved, and not statable: that a *particular* tool calls `page`. A property
of a result cannot distinguish an implementation that calls it from one that does
not, and `Page` cannot see its callers. An application states what
it can by feeding **the page function the tool serves** through `chainOf`, and
checks the wiring through the real dispatcher at run time.
-/

namespace Mcp

namespace Page

variable {α : Type}
variable {key : α → String}
variable {l rest pre post : List α}
variable {c : String}
variable {limit : Nat}

/-! ## Where a cursor lands -/

/-- The elements of `l` after the **first** element whose key is `c`; `none`
when no element has that key. -/
def after? (key : α → String) (c : String) : List α → Option (List α)
  | [] => none
  | a :: rest => if key a = c then some rest else after? key c rest

theorem after?_cons_of_eq {a : α} (h : key a = c) :
    after? key c (a :: rest) = some rest := by
  simp [after?, h]

theorem after?_cons_of_ne {a : α} (h : key a ≠ c) :
    after? key c (a :: rest) = after? key c rest := by
  simp [after?, h]

/-- Walking past a prefix none of whose keys is `c`. -/
theorem after?_append_of_eq {a : α} (h : key a = c) (hpre : ∀ b ∈ pre, key b ≠ c) :
    after? key c (pre ++ a :: rest) = some rest := by
  induction pre with
  | nil => simpa using after?_cons_of_eq h
  | cons b pre ih =>
    rw [List.cons_append, after?_cons_of_ne (hpre b List.mem_cons_self)]
    exact ih fun x hx => hpre x (List.mem_cons_of_mem b hx)

/-- The other direction: what `after?` found is the **first** such element. -/
theorem after?_split {c : String} :
    ∀ {l rest : List α}, after? key c l = some rest →
      ∃ pre a, l = pre ++ a :: rest ∧ key a = c ∧ ∀ b ∈ pre, key b ≠ c
  | [], rest, h => by simp [after?] at h
  | a :: l, rest, h => by
    by_cases ha : key a = c
    · rw [after?_cons_of_eq ha] at h
      cases h
      exact ⟨[], a, rfl, ha, by simp⟩
    · rw [after?_cons_of_ne ha] at h
      obtain ⟨pre, b, heq, hkb, hpre⟩ := after?_split h
      refine ⟨a :: pre, b, by simp [heq], hkb, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact hpre x hx

/-- **Where a cursor points**: `after?` splits the listing at the *first*
element with that key — some prefix, that element, then the rest, and no
earlier element carries the key. -/
theorem after?_eq_some_iff {c : String} {l rest : List α} :
    after? key c l = some rest ↔
      ∃ pre a, l = pre ++ a :: rest ∧ key a = c ∧ ∀ b ∈ pre, key b ≠ c :=
  ⟨after?_split, fun ⟨_, _, heq, hkey, hpre⟩ => heq ▸ after?_append_of_eq hkey hpre⟩

/-- **A prefix of a listing with distinct keys holds no key of what follows** —
which is what makes a cursor's landing place unique, and so a page boundary an
*element* rather than a position. -/
theorem key_ne_of_nodup_append (hnd : (l.map key).Nodup) {a : α}
    (hl : l = pre ++ a :: post) : ∀ b ∈ pre, key b ≠ key a := by
  subst hl
  have hmap : ((pre ++ a :: post).map key) = pre.map key ++ (key a) :: (post.map key) := by
    simp
  have hdisj := (List.nodup_append.mp (hmap ▸ hnd)).2.2
  intro b hb hbk
  exact hdisj (key b) (List.mem_map_of_mem hb) (key a) List.mem_cons_self hbk

/-! ## A page -/

/-- Why a page could not be served. -/
inductive PageError where
  /-- No element of this listing has the key the cursor names: the listing
  changed (the element moved or went away), or the cursor came from a listing
  with another filter. -/
  | unknownCursor (cursor : String)
  /-- A `limit` of `0`: such a page cannot make progress — it would mint the
  same cursor again, and a client that follows cursors would never end. -/
  | zeroLimit
  deriving DecidableEq, Repr

/-- What the caller is told. A refusal is a **tool execution error**, so the
model can correct itself: omit the cursor and start again. -/
def PageError.describe : PageError → String
  | .unknownCursor c =>
    s!"no card in this listing has the key {String.quote c}, so there is nothing to continue from: \
       the deck may have changed, or the cursor may come from a differently filtered listing. Call \
       again WITHOUT `cursor` to start from the first page."
  | .zeroLimit =>
    "limit must be at least 1: a page of no cards would mint the same cursor again, and paging would \
     never end."

instance : ToString PageError := ⟨PageError.describe⟩

/-- The element a page ends at — the last of `rest.take limit` (which is the
page), or `none` when the page took everything left. -/
def lastServed? (rest : List α) (limit : Nat) : Option α :=
  if rest.length ≤ limit then none else (rest.take limit).getLast?

/-- The next page's cursor: the key of the element the page ended at. -/
def nextOf (key : α → String) (rest : List α) (limit : Nat) : Option String :=
  (lastServed? rest limit).map key

/-- **A page of `l`**: up to `limit` elements after the element named by
`cursor` (`none`: from the start), with the next page's cursor. -/
def page (key : α → String) (l : List α) (cursor : Option String) (limit : Nat) :
    Except PageError (List α × Option String) :=
  if limit = 0 then .error .zeroLimit
  else
    match cursor with
    | none => .ok (l.take limit, nextOf key l limit)
    | some c =>
      match after? key c l with
      | none => .error (.unknownCursor c)
      | some rest => .ok (rest.take limit, nextOf key rest limit)

/-! ## What a page is -/

theorem page_none (hlim : limit ≠ 0) :
    page key l none limit = .ok (l.take limit, nextOf key l limit) := by
  simp [page, hlim]

theorem page_some (hlim : limit ≠ 0) (h : after? key c l = some rest) :
    page key l (some c) limit = .ok (rest.take limit, nextOf key rest limit) := by
  simp [page, hlim, h]

theorem page_unknown (hlim : limit ≠ 0) (h : after? key c l = none) :
    page key l (some c) limit = .error (.unknownCursor c) := by
  simp [page, hlim, h]

/-- **A page serves a contiguous run**: the listing is a prefix, the page, and
the rest — for `none` from the very start, for a cursor just past that element.
Nothing before the run is served again, nothing after it is dropped. -/
theorem page_items (hlim : limit ≠ 0) {cursor : Option String} {items : List α}
    {next : Option String} (h : page key l cursor limit = .ok (items, next)) :
    ∃ pre rest, l = pre ++ items ++ rest := by
  cases cursor with
  | none =>
    rw [page_none hlim] at h
    cases h
    exact ⟨[], l.drop limit, by rw [List.nil_append, List.take_append_drop limit l]⟩
  | some c =>
    cases ha : after? key c l with
    | none =>
      rw [page_unknown hlim ha] at h
      cases h
    | some rest =>
      rw [page_some hlim ha] at h
      cases h
      obtain ⟨pre, a, hl, _, _⟩ := after?_eq_some_iff.mp ha
      refine ⟨pre ++ [a], rest.drop limit, ?_⟩
      rw [hl, ← List.singleton_append]
      simp only [List.append_assoc, List.take_append_drop limit rest]

/-- No page is longer than `limit`. -/
theorem page_items_length_le (hlim : limit ≠ 0) {cursor : Option String} {items : List α}
    {next : Option String} (h : page key l cursor limit = .ok (items, next)) :
    items.length ≤ limit := by
  cases cursor with
  | none => rw [page_none hlim] at h; cases h; exact List.length_take_le _ _
  | some c =>
    cases ha : after? key c l with
    | none => rw [page_unknown hlim ha] at h; cases h
    | some rest => rw [page_some hlim ha] at h; cases h; exact List.length_take_le _ _

/-- A page that took everything left ends at nothing. -/
theorem lastServed?_eq_none_of_le (h : rest.length ≤ limit) :
    lastServed? rest limit = none := by
  simp [lastServed?, h]

/-- A page that did not take everything left ends at its last element. -/
theorem lastServed?_eq_some (h : ¬ rest.length ≤ limit) :
    lastServed? rest limit = (rest.take limit).getLast? := by
  simp [lastServed?, h]

/-- The next page's cursor, when there is one. -/
theorem nextOf_eq_some (h : ¬ rest.length ≤ limit) {a : α}
    (ha : (rest.take limit).getLast? = some a) : nextOf key rest limit = some (key a) := by
  simp [nextOf, lastServed?, h, ha]

/-- No cursor when the page took everything left: the listing ends here. -/
theorem nextOf_eq_none_of_le (h : rest.length ≤ limit) : nextOf key rest limit = none := by
  simp [nextOf, lastServed?, h]

/-- A `take` of at least one element has a last one. -/
theorem take_getLast?_ne_none (hlim : 0 < limit) (h : limit ≤ rest.length) :
    (rest.take limit).getLast? ≠ none := by
  intro hnone
  rw [List.getLast?_eq_none_iff] at hnone
  have hpos : 0 < (rest.take limit).length := by
    rw [List.length_take, Nat.min_eq_left h]; omega
  rw [hnone] at hpos
  simp at hpos

/-- **Following a page's cursor lands exactly where the page stopped**: the
elements after the page's last one — none of them served before, none skipped.

`pre` is the listing up to the start of `rest` (the caller's bookkeeping) and
`ha` names the element the page ended at (its last). -/
theorem after?_next (hnd : (l.map key).Nodup) (hl : l = pre ++ rest) {a : α}
    (ha : (rest.take limit).getLast? = some a) :
    after? key (key a) l = some (rest.drop limit) := by
  have hne : rest.take limit ≠ [] := by
    intro hnil; rw [hnil] at ha; cases ha
  have hlast : (rest.take limit).getLast hne = a := by
    have hsome : some ((rest.take limit).getLast hne) = some a := by
      rw [← List.getLast?_eq_some_getLast hne]; exact ha
    exact Option.some.inj hsome
  have hpage : (rest.take limit).dropLast ++ [a] = rest.take limit := by
    rw [← hlast, List.dropLast_concat_getLast hne]
  have hrestX : rest = (rest.take limit).dropLast ++ a :: rest.drop limit := by
    calc rest = rest.take limit ++ rest.drop limit := (List.take_append_drop limit rest).symm
      _ = ((rest.take limit).dropLast ++ [a]) ++ rest.drop limit := by rw [hpage]
      _ = (rest.take limit).dropLast ++ ([a] ++ rest.drop limit) := by rw [List.append_assoc]
      _ = (rest.take limit).dropLast ++ a :: rest.drop limit := by rw [List.singleton_append]
  have hl' : l = (pre ++ (rest.take limit).dropLast) ++ a :: rest.drop limit := by
    have hassoc : pre ++ ((rest.take limit).dropLast ++ a :: rest.drop limit)
        = (pre ++ (rest.take limit).dropLast) ++ a :: rest.drop limit := by
      rw [List.append_assoc]
    rw [← hassoc, ← hrestX, ← hl]
  refine after?_eq_some_iff (c := key a) (rest := rest.drop limit) |>.mpr
    ⟨pre ++ (rest.take limit).dropLast, a, hl', rfl, ?_⟩
  intro b hb
  refine key_ne_of_nodup_append hnd hl' b ?_
  rcases List.mem_append.mp hb with hb | hb
  · exact List.mem_append_left _ hb
  · exact List.mem_append_right _ hb

/-! ## Following the cursors -/

/-- A pager: the page of a listing at a cursor (its `limit` closed over). -/
abbrev Pager (α : Type) := List α → Option String → Except PageError (List α × Option String)

/-- **The pages from a page onward**: the page's elements, then the pages from
the cursor it minted, `fuel` pages at most. It takes the page RESULT as an
argument rather than computing it, so its theorems are about a value the caller
already has — no dependent elimination on which page was served. -/
def chainFrom (p : Pager α) (l : List α) :
    Nat → Except PageError (List α × Option String) → List (List α)
  | 0, _ => []
  | fuel + 1, r =>
    match r with
    | .error _ => []
    | .ok (items, next) => items :: (match next with
        | none => []
        | some c => chainFrom p l fuel (p l (some c)))

/-- **The client's loop, over the server's page function**: each page is `p` at
the previous page's cursor, until a page mints none (or `p` refuses), `fuel`
pages at most. Exactly what `Mcp.ClientListing.listPages` does to a tool result,
whose fetch reads `structuredContent` and its `nextCursor`. -/
def chainOf (p : Pager α) (l : List α) (fuel : Nat) (cur : Option String) : List (List α) :=
  chainFrom p l fuel (p l cur)

/-- `page`, with its `limit` closed over: the pager a tool serves. An `abbrev`,
so a theorem that rewrites `page` at a caller also sees `pager` (the two are
one function, and proofs should not have to unfold a `def` to say so). -/
abbrev pager (key : α → String) (limit : Nat) : Pager α := fun l cur => page key l cur limit

/-- **One page, then the rest.** -/
theorem chainFrom_ok_succ (p : Pager α) (l : List α) (fuel : Nat) {items : List α}
    {next : Option String} :
    chainFrom p l (fuel + 1) (.ok (items, next)) = items :: (match next with
      | none => []
      | some c => chainFrom p l fuel (p l (some c))) := rfl

/-- …and flattened. -/
theorem chainFrom_ok_succ_flatten (p : Pager α) (l : List α) (fuel : Nat) {items : List α}
    {next : Option String} :
    (chainFrom p l (fuel + 1) (.ok (items, next))).flatten =
      items ++ (match next with
        | none => []
        | some c => (chainFrom p l fuel (p l (some c))).flatten) := by
  rw [chainFrom_ok_succ]
  cases next <;> simp

/-- A page of the chain is this page, or a page of the chain from its cursor. -/
theorem mem_chainFrom_ok_succ (p : Pager α) (l : List α) (fuel : Nat) {items : List α}
    {next : Option String} {q : List α} :
    q ∈ chainFrom p l (fuel + 1) (.ok (items, next)) ↔
      q = items ∨ ∃ c, next = some c ∧ q ∈ chainFrom p l fuel (p l (some c)) := by
  rw [chainFrom_ok_succ]
  cases next <;> simp

/-- A refused page ends the chain. -/
theorem chainFrom_err (p : Pager α) (l : List α) (fuel : Nat) (e : PageError) :
    chainFrom p l (fuel + 1) (.error e) = [] := rfl

/-- **Every page is short enough.** -/
theorem chainOf_length_le (hlim : 0 < limit) :
    ∀ (fuel : Nat) (cur : Option String) (q : List α),
      q ∈ chainOf (pager key limit) l fuel cur → q.length ≤ limit := by
  intro fuel
  induction fuel with
  | zero => intro cur q h; simp [chainOf, chainFrom] at h
  | succ fuel ih =>
    intro cur q h
    cases hp : pager key limit l cur with
    | error e =>
      rw [show chainOf (pager key limit) l (fuel + 1) cur
            = chainFrom (pager key limit) l (fuel + 1) (.error e) from by
          simp only [chainOf]; rw [hp]] at h
      rw [chainFrom_err] at h
      cases h
    | ok pr =>
      obtain ⟨items, next⟩ := pr
      have hc : chainOf (pager key limit) l (fuel + 1) cur
          = chainFrom (pager key limit) l (fuel + 1) (.ok (items, next)) := by
        simp only [chainOf]; rw [hp]
      rw [hc, mem_chainFrom_ok_succ] at h
      rcases h with rfl | ⟨c, _, hq⟩
      · exact page_items_length_le (by omega) hp
      · exact ih (some c) q hq

/-- **The pages are the listing** — following the cursors `page` mints yields
every element of the listing, in order, exactly once.

`pre` is the part of the listing before `rest`; `cur` names the last element of
`pre` (`none` when `pre` is empty and the listing starts at `rest`). -/
theorem chain_rest (hnd : (l.map key).Nodup) (hlim : 0 < limit) :
    ∀ (fuel : Nat) (pre rest : List α) (cur : Option String),
      l = pre ++ rest →
      (cur = none → pre = []) →
      (∀ c, cur = some c → after? key c l = some rest) →
      rest.length ≤ fuel →
      (chainOf (pager key limit) l fuel cur).flatten = rest := by
  intro fuel
  induction fuel with
  | zero =>
    intro pre rest cur _ _ _ hlen
    have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hrest
    simp [chainOf, chainFrom]
  | succ fuel ih =>
    intro pre rest cur hpre hnil hafter hlen
    -- the page at `cur`, as a value, and the equation saying so
    have hok : pager key limit l cur = .ok (rest.take limit, nextOf key rest limit) := by
      cases cur with
      | none =>
        have hpre0 : pre = [] := hnil rfl
        have hl : l = rest := by simpa [hpre0] using hpre
        have h := page_none (key := key) (limit := limit) (l := l) (by omega)
        rw [hl] at h ⊢
        exact h
      | some c => exact page_some (key := key) (limit := limit) (l := l) (by omega) (hafter c rfl)
    cases hp : pager key limit l cur with
    | error e => rw [hp] at hok; cases hok
    | ok pr =>
      obtain ⟨items, next⟩ := pr
      rw [hp] at hok
      cases hok
      have hc : chainOf (pager key limit) l (fuel + 1) cur
          = chainFrom (pager key limit) l (fuel + 1)
              (.ok (rest.take limit, nextOf key rest limit)) := by
        simp only [chainOf]; rw [hp]
      rw [hc, chainFrom_ok_succ_flatten]
      by_cases hle : rest.length ≤ limit
      · rw [nextOf_eq_none_of_le hle]
        simp [List.take_of_length_le hle]
      · have hmore : limit < rest.length := by omega
        cases hgl : (rest.take limit).getLast? with
        | none => exact absurd hgl (take_getLast?_ne_none (rest := rest) (by omega) (by omega))
        | some a =>
          have hnext : after? key (key a) l = some (rest.drop limit) :=
            after?_next (pre := pre) (rest := rest) hnd hpre hgl
          have hlen' : (rest.drop limit).length ≤ fuel := by
            rw [List.length_drop]
            have h2 : (fuel + 1) - limit ≤ fuel :=
              Nat.sub_le_iff_le_add.mpr (by omega)
            exact Nat.le_trans (Nat.sub_le_sub_right hlen limit) h2
          rw [nextOf_eq_some (by omega) hgl]
          show rest.take limit
              ++ (chainOf (pager key limit) l fuel (some (key a))).flatten = rest
          obtain ⟨pre', w, hm, _, _⟩ := after?_eq_some_iff.mp hnext
          have hpre' : l = (pre' ++ [w]) ++ rest.drop limit := by rw [hm]; simp
          rw [ih (pre := pre' ++ [w]) (rest := rest.drop limit) (cur := some (key a)) hpre'
            (by simp) ?_ hlen']
          · exact List.take_append_drop limit rest
          · intro c' hc'
            cases hc'
            exact hnext

/-- **Following the cursors covers the listing, exactly once, in order.** The
headline: a model that reads page 1 and follows `nextCursor` sees every element
a listing would have returned, and none twice. -/
theorem chain_flatten (hnd : (l.map key).Nodup) (hlim : 0 < limit) :
    (chainOf (pager key limit) l (l.length + 1) none).flatten = l :=
  chain_rest hnd hlim _ [] l none (by simp) (by simp) (by simp) (by simp)

/-- …and so **no key is served twice** (`chain_flatten`, with the listing's
keys distinct) — the property a client's repeated-cursor refusal protects. -/
theorem chain_keys (hnd : (l.map key).Nodup) (hlim : 0 < limit) :
    (chainOf (pager key limit) l (l.length + 1) none).flatten.map key = l.map key := by
  rw [chain_flatten hnd hlim]

/-! ## With teeth: the server that serves one page and mints no cursor -/

/-- A short listing with distinct keys, for the `Spec` below. -/
def specFixture : List String := ["a", "b", "c"]

theorem specFixture_nodup : specFixture.Nodup := by decide

/-- **A plausible wrong pager**: serve the first page and mint no cursor — the
server that ignores paging, exactly as a client that ignores `nextCursor`
(`Mcp.Listing.firstPageOnly`) ignores the other half. -/
def firstPageOnly : Pager String := fun l _ => .ok (l.take 2, none)

theorem firstPageOnly_misses :
    (chainOf firstPageOnly specFixture 4 none).flatten ≠ specFixture := by
  decide

/-- **The property, with a counter that is the real mistake.** `impl` is `page`
at the identity key, so its pages are the fixture; `counter` serves the first
page and stops, and `rejects` proves the property rejects it. A "the first page
is a prefix" version would accept both and say nothing. -/
def pagingSpec : Formality.Spec (Pager String) where
  prop := fun p => (chainOf p specFixture (specFixture.length + 1) none).flatten = specFixture
  impl := pager id 2
  satisfies := chain_flatten specFixture_nodup (by decide)
  counter := firstPageOnly
  rejects := firstPageOnly_misses

end Page

end Mcp
