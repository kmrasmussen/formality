-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.ClientSchema
public import Spec
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.ClientListing` — reading the whole tool list, and reading it again once

Two drivers the client (`Mcp.Client`) runs, each written once,
over any monad, so that the theorems below are about the code the client
runs and not about a model of it: `Connection` instantiates them at `IO`;
the theorems instantiate them at `Id` (a server that answers by cursor) or at
a state monad that records every request (a server that answers by history).

## `tools/list` is paginated (MCP, "Pagination")

"The **cursor** is an opaque string token"; "Clients **SHOULD**: Treat a
missing `nextCursor` as the end of results"; "Clients **MUST** treat cursors
as opaque tokens: … Don't make any determination based on cursor value other
than whether a non-null value was provided (e.g. an empty string is a valid
cursor and thus **MUST NOT** be treated as the end of results)" (quoted from
the protocol's pagination page).

`listPages` follows `nextCursor` until a page has none (absent or `null`),
sending each cursor back as it was received. Two refusals, both typed
(`ListingFailure`), so a server cannot hang the client:

* **at most `maxPages` requests** (`requests_bounded`); a listing longer than
  that is `tooManyPages`. The bound is the caller's (`Connection.maxPages`).
* **a cursor seen twice is refused** (`cursorRepeated`), before it is sent
  again: no cursor is ever requested twice (`requests_nodup`).

What it returns is **the chain of pages the server served**, in order, from
the first request to the page without a cursor (`listPages_chain`;
`pagesSpec`, whose counter is a client that reads one page: the first page,
its `nextCursor` ignored). The table the client checks calls against is
`ToolTable.ofPages`: **the table of every descriptor of every page**, read by
`readTool` exactly as one page's are (`ofPages_read`, `ofPages_complete`).

### Two decisions about a listing that cannot be trusted

* **A name on two pages is `ambiguous`, both refused** — as two descriptors of
  one name on one page already are. Not last-wins: which
  descriptor the server checks a call against is not knowable, and a table
  that depends on where the server cut its pages would let pagination change
  what is called (`ofPages` depends only on the descriptors, in order, not on
  the cut). Fail closed: the tool is not called; the rest of the list is.
* **A repeated cursor is a loop.** Comparing two cursors for equality is not
  reading them — no format is assumed, nothing is parsed or modified — but it
  is "a determination based on cursor value", which the MUST above forbids in
  its widest reading. It is made because the revision is stateless: a
  request is its params, so a cursor sent twice asks for the same page twice,
  and a server that answers it with the same cursor again never ends. A
  server whose list changes between requests may in principle hand back an
  earlier cursor and mean a different page by it; this client refuses such
  a listing (`cursorRepeated`), and the caller may list again. A *Formality
  strengthening*, declared: it refuses only listings whose cursors cycle,
  which the `maxPages` bound would refuse anyway, one round trip per page
  later.

## Re-listing once (MCP, Streamable HTTP "Client Behavior"; tools)

"If the server rejects a request with a `HeaderMismatch` error because
required `Mcp-Param-*` headers are missing or do not match the body, the
client **SHOULD** call `tools/list` to check for changes to the tool's
`inputSchema`, then retry the original request with the appropriate headers."
`relistOnce` does that, for a `tools/call` refused with `-32020` or `-32602`
(the code a server answers arguments its current schema refuses): one
re-listing, one retry, then the retry's own outcome — typed, as every outcome
of the client is — and never a third request (`relistOnce_trace`;
`relistOnceSpec`, whose counter re-lists and retries for as long as the
server refuses).
-/

open Rfc8259 (JsonValue)

namespace Mcp

/-! ## Pages -/

/-- **Why a listing stopped before its last page.** -/
inductive ListingFailure where
  /-- The server handed back a cursor this listing already followed: its
  pages cycle. -/
  | cursorRepeated (cursor : String)
  /-- The listing has more than `limit` pages (`Connection.maxPages`). -/
  | tooManyPages (limit : Nat)
  /-- `nextCursor` is neither a string nor `null`. -/
  | cursorNotString
  /-- A `tools/list` answered as needing input (MRTR): a listing is not
  interactive. -/
  | inputRequired
  deriving DecidableEq, Repr

def ListingFailure.describe : ListingFailure → String
  | .cursorRepeated c => s!"tools/list handed back the cursor {String.quote c} a second time (the pages cycle)"
  | .tooManyPages n => s!"tools/list has more than {n} pages (the client's limit)"
  | .cursorNotString => "tools/list's nextCursor is neither a string nor null"
  | .inputRequired => "tools/list answered input_required"

instance : ToString ListingFailure := ⟨ListingFailure.describe⟩

/-- The result member naming the cursor of the next page. -/
def nextCursorKey : String := "nextCursor"

/-- The request parameter carrying a cursor back. -/
def cursorKey : String := "cursor"

/-- **A page, as this client reads one**: the result as the server sent it,
and the cursor after it — `none` when `nextCursor` is absent or `null`, the
end of the list; any string otherwise, the empty one included (MCP: an empty
string "MUST NOT be treated as the end of results"). -/
structure ToolsPage where
  result : JsonValue
  next : Option String

/-- Read a `tools/list` result as a page. -/
def ToolsPage.read (result : JsonValue) : Except ListingFailure ToolsPage :=
  match result.lookup nextCursorKey with
  | none | some .null => .ok ⟨result, none⟩
  | some (.str c) => .ok ⟨result, some c⟩
  | some _ => .error .cursorNotString

/-- **Every string is a cursor** — the empty one included, which MCP says
"MUST NOT be treated as the end of results" — and is kept as it was sent. -/
theorem ToolsPage.read_string {r : JsonValue} {c : String}
    (h : r.lookup nextCursorKey = some (.str c)) :
    ToolsPage.read r = .ok ⟨r, some c⟩ := by
  simp [ToolsPage.read, h]

/-- **The list ends exactly where `nextCursor` is absent or `null`.** -/
theorem ToolsPage.read_end {r : JsonValue} {page : ToolsPage}
    (h : ToolsPage.read r = .ok page) :
    page.next = none ↔ (r.lookup nextCursorKey = none ∨ r.lookup nextCursorKey = some .null) := by
  unfold ToolsPage.read at h
  split at h <;> rename_i hl <;> cases h <;> simp [hl]

/-- The params of the request for the page at `cursor` (`none`: the first). -/
def pageParams : Option String → List (String × JsonValue)
  | none => []
  | some c => [(cursorKey, .str c)]

/-! ## The table of a listing -/

/-- **The table a listing gives**: the table of every descriptor of every
page, in order — read, and refused, exactly as one page's are
(`ToolTable.ofDescriptors`). -/
def ToolTable.ofPages (pages : List JsonValue) : ToolTable :=
  ToolTable.ofDescriptors (pages.flatMap descriptorsOf)

/-- One page is the table of that page, as before pagination. -/
theorem ToolTable.ofPages_single (p : JsonValue) : ToolTable.ofPages [p] = ToolTable.ofList p := by
  simp [ToolTable.ofPages, ToolTable.ofList]

/-- **Every tool the table will call was read, as today, from a descriptor
on one of the pages**: `readTool`'s reading of it, never a default. -/
theorem ToolTable.ofPages_read {ps : List JsonValue} {r : ReadTool}
    (h : r ∈ (ToolTable.ofPages ps).read) :
    ∃ p ∈ ps, ∃ d ∈ descriptorsOf p, readTool d = .ok r := by
  obtain ⟨d, hd, hr⟩ := ToolTable.ofDescriptors_read h
  obtain ⟨p, hp, hdp⟩ := List.mem_flatMap.mp hd
  exact ⟨p, hp, d, hdp, hr⟩

/-- **…and every tool read from any page is in the table, unless its name is
named twice across the whole listing**: the table is the union of the pages,
less the names that are ambiguous over all of them. -/
theorem ToolTable.ofPages_complete {ps : List JsonValue} {p d : JsonValue} {r : ReadTool}
    (hp : p ∈ ps) (hd : d ∈ descriptorsOf p) (hr : readTool d = .ok r)
    (hu : (namesOf (ps.flatMap descriptorsOf)).count r.name ≤ 1) :
    r ∈ (ToolTable.ofPages ps).read := by
  simp only [ToolTable.ofPages, ToolTable.ofDescriptors, List.mem_filterMap, List.mem_map]
  refine ⟨.ok r, ⟨d, List.mem_flatMap.mpr ⟨p, hp, hd⟩, hr⟩, ?_⟩
  simp only [keepRead, gt_iff_lt, decide_eq_true_eq]
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

/-- **What the client hands its caller for a listing**: the one page as the
server sent it; for several, the first page with `tools` the descriptors of
all of them and no `nextCursor` — the list as an unpaginated server would
have sent it. -/
def joinPages : List JsonValue → JsonValue
  | [p] => p
  | ps =>
    let rest := match ps.head? with
      | some (.obj ms) => ms.filter fun (k, _) => k != "tools" && k != nextCursorKey
      | _ => []
    .obj (("tools", .arr (ps.flatMap descriptorsOf)) :: rest)

/-- **The caller and the table read the same list**: the table of the
result handed to the caller is the table of the listing. -/
theorem ToolTable.ofList_joinPages (ps : List JsonValue) :
    ToolTable.ofList (joinPages ps) = ToolTable.ofPages ps := by
  match ps with
  | [p] => exact (ToolTable.ofPages_single p).symm
  | [] => simp [joinPages, ToolTable.ofList, ToolTable.ofPages, descriptorsOf]
  | _ :: _ :: _ =>
    simp [joinPages, ToolTable.ofList, ToolTable.ofPages, descriptorsOf]

/-! ## The listing driver -/

namespace Listing

/-- **Read every page**: request the first, then follow each `nextCursor`
until a page has none — at most `maxPages` requests, and never a cursor this
listing already followed. `fetch cur` is one `tools/list` request for the
page at `cur`; a failure of it ends the listing with that failure. -/
def listPages {m : Type → Type} [Monad m] {ε : Type} (lift : ListingFailure → ε)
    (fetch : Option String → m (Except ε ToolsPage)) (maxPages : Nat) :
    m (Except ε (List JsonValue)) :=
  go maxPages none []
where
  /-- `fuel` requests left; the page at `cur` next; `sent` the cursors
  followed. -/
  go : Nat → Option String → List String → m (Except ε (List JsonValue))
  | 0, _, _ => pure (.error (lift (.tooManyPages maxPages)))
  | fuel + 1, cur, sent => do
    match ← fetch cur with
    | .error e => pure (.error e)
    | .ok page =>
      match page.next with
      | none => pure (.ok [page.result])
      | some c =>
        if sent.contains c then pure (.error (lift (.cursorRepeated c)))
        else do
          match ← go fuel (some c) (c :: sent) with
          | .ok rest => pure (.ok (page.result :: rest))
          | .error e => pure (.error e)

/-! ### What a listing returns: the server's chain of pages -/

/-- A server that answers each cursor with a page (or an error). -/
abbrev Server (ε : Type) := Option String → Except ε ToolsPage

/-- **The chain of pages `srv` serves from `cur`**: its page there, and, if
that page names a next cursor, the chain from it — ending at a page that
names none. -/
inductive Chain {ε : Type} (srv : Server ε) : Option String → List JsonValue → Prop
  | last {cur : Option String} {page : ToolsPage} :
      srv cur = .ok page → page.next = none → Chain srv cur [page.result]
  | step {cur : Option String} {page : ToolsPage} {c : String} {rest : List JsonValue} :
      srv cur = .ok page → page.next = some c → Chain srv (some c) rest →
      Chain srv cur (page.result :: rest)

/-- `Id`'s bind is application (`rfl`), stated for the proofs below (not `@[simp]`: a global rewrite of `Id` would change the normal form every other proof in the tree meets). -/
theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

/-- `Id`'s `pure` is the value (`rfl`), stated for the proofs below (not `@[simp]`: a global rewrite of `Id` would change the normal form every other proof in the tree meets). -/
theorem id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl

theorem go_chain {ε : Type} {lift : ListingFailure → ε} {srv : Server ε} {maxPages : Nat} :
    ∀ (fuel : Nat) (cur : Option String) (sent : List String) (ps : List JsonValue),
      listPages.go (m := Id) lift srv maxPages fuel cur sent = .ok ps → Chain srv cur ps
  | 0, _, _, _, h => by simp [listPages.go] at h
  | fuel + 1, cur, sent, ps, h => by
    simp only [listPages.go, id_bind, id_pure] at h
    cases hf : srv cur with
    | error e => rw [hf] at h; cases h
    | ok page =>
      rw [hf] at h
      simp only at h
      cases hn : page.next with
      | none => rw [hn] at h; cases h; exact .last hf hn
      | some c =>
        rw [hn] at h
        simp only at h
        split at h
        · cases h
        · cases hg : listPages.go (m := Id) lift srv maxPages fuel (some c) (c :: sent) with
          | error e => rw [hg] at h; cases h
          | ok rest =>
            rw [hg] at h; cases h
            exact .step hf hn (go_chain fuel (some c) (c :: sent) rest hg)

/-- **A listing returns exactly the pages the server served**, from the first
request to the page without a cursor, in order — none skipped, none twice,
none invented. -/
theorem listPages_chain {ε : Type} {lift : ListingFailure → ε} {srv : Server ε} {maxPages : Nat}
    {ps : List JsonValue} (h : listPages (m := Id) lift srv maxPages = .ok ps) :
    Chain srv none ps :=
  go_chain _ _ _ _ h

/-- A chain is never empty: a listing returns at least the first page. -/
theorem Chain.ne_nil {ε : Type} {srv : Server ε} {cur : Option String} {ps : List JsonValue}
    (h : Chain srv cur ps) : ps ≠ [] := by
  cases h <;> simp

/-- **A server whose pages cycle has no chain** — a cursor that leads back to
itself never reaches a page without one — so no listing of it succeeds. -/
theorem Chain.not_selfLoop {ε : Type} {srv : Server ε} {c : String}
    (hl : ∀ page, srv (some c) = .ok page → page.next = some c) :
    ∀ {ps}, ¬ Chain srv (some c) ps := by
  intro ps h
  generalize hcur : some c = cur at h
  induction h with
  | last hs hn => subst hcur; rw [hl _ hs] at hn; cases hn
  | step hs hn _ ih =>
    subst hcur; rw [hl _ hs] at hn; cases hn; exact ih rfl

/-! ### With teeth: the client that read the first page only -/

/-- A lister: a server and a page bound to the pages read, or why none are. -/
abbrev Lister := Server ListingFailure → Nat → Except ListingFailure (List JsonValue)

/-- **The property**: every listing a lister completes is the server's chain
of pages from the first request. -/
def ReadsTheChain (l : Lister) : Prop :=
  ∀ srv maxPages ps, l srv maxPages = .ok ps → Chain srv none ps

/-- **A client that reads the first page only**: the first page is the list, its
`nextCursor` ignored — every tool past it `notListed`. -/
def firstPageOnly : Lister := fun srv _ => (srv none).map fun p => [p.result]

/-- A two-page server: `{"tools":[]}` then, at cursor `""` (a valid cursor,
not the end), `{"tools":[]}` again with no cursor. -/
def twoPages : Server ListingFailure
  | none => .ok ⟨.obj [], some ""⟩
  | some _ => .ok ⟨.obj [("tools", .arr [])], none⟩

theorem firstPageOnly_misses : ¬ ReadsTheChain firstPageOnly := by
  intro h
  have hc := h twoPages 1 [.obj []] rfl
  generalize hps : [JsonValue.obj []] = ps at hc
  cases hc with
  | last hs hn =>
    have := congrArg (Except.map ToolsPage.next) hs
    simp [twoPages, Except.map, hn] at this
  | step _ _ hr =>
    obtain ⟨-, rfl⟩ := List.cons.inj hps
    exact hr.ne_nil rfl

/-- **The listing reads the server's chain, with teeth**: `listPages`
satisfies it; the first-page-only client does not, on a server whose list
continues past an empty-string cursor. -/
def pagesSpec : Formality.Spec Lister where
  prop := ReadsTheChain
  impl := fun srv maxPages => listPages (m := Id) id srv maxPages
  satisfies := fun _ _ _ h => listPages_chain h
  counter := firstPageOnly
  rejects := firstPageOnly_misses

/-! ### What a listing requests: at most `maxPages`, no cursor twice

Stated for a server that answers by **history** — any function of every
request before — so for any server a run of the client can meet: the client
is deterministic, so a run is fixed by the answers it received, and those are
some history's. -/

/-- A server answering each request from the requests before it. -/
abbrev HistoryServer (ε : Type) := List (Option String) → Option String → Except ε ToolsPage

/-- One request, recorded: the cursor is appended to the history. -/
def recordedFetch {ε : Type} (srv : HistoryServer ε) (cur : Option String) :
    StateM (List (Option String)) (Except ε ToolsPage) :=
  modifyGet fun h => (srv h cur, h ++ [cur])

/-- The requests a listing makes, in order. -/
def requests {ε : Type} (lift : ListingFailure → ε) (srv : HistoryServer ε) (maxPages : Nat) :
    List (Option String) :=
  ((listPages lift (recordedFetch srv) maxPages).run []).2

/-- The state after `pure` is the state before (`rfl`), stated for the proofs below (not `@[simp]`: a global rewrite of `Id` would change the normal form every other proof in the tree meets). -/
theorem id_pure_snd {α β : Type} (x : α × β) : (pure x : Id (α × β)).snd = x.2 := rfl

theorem go_requests {ε : Type} {lift : ListingFailure → ε} {srv : HistoryServer ε} {maxPages : Nat} :
    ∀ (fuel : Nat) (cur : Option String) (sent : List String) (h : List (Option String)),
      (∀ c, cur = some c → c ∈ sent) →
      ∃ new, ((listPages.go lift (recordedFetch srv) maxPages fuel cur sent).run h).2 = h ++ new ∧
        new.length ≤ fuel ∧ new.Nodup ∧ ∀ x ∈ new, x = cur ∨ ∃ c, x = some c ∧ c ∉ sent
  | 0, _, _, h, _ => ⟨[], by simp [listPages.go, id_pure_snd]⟩
  | fuel + 1, cur, sent, h, hcur => by
    simp only [listPages.go, recordedFetch, StateT.run_bind, StateT.run_modifyGet, id_bind, id_pure]
    cases hs : srv h cur with
    | error e => exact ⟨[cur], by simp [id_pure_snd]⟩
    | ok page =>
      simp only
      cases hn : page.next with
      | none => exact ⟨[cur], by simp [id_pure_snd]⟩
      | some c =>
        simp only
        split
        · exact ⟨[cur], by simp [id_pure_snd]⟩
        · rename_i hc
          have hc' : c ∉ sent := by simpa using hc
          obtain ⟨new, hnew, hlen, hnd, hin⟩ :=
            go_requests fuel (some c) (c :: sent) (h ++ [cur])
              (fun c' he => by cases he; exact List.mem_cons_self)
          refine ⟨cur :: new, ?_, ?_, ?_, ?_⟩
          · simp only [StateT.run_bind, id_bind]
            cases hr : (listPages.go lift (recordedFetch srv) maxPages fuel (some c) (c :: sent)).run
                (h ++ [cur]) with
            | mk res s' =>
              rw [hr] at hnew
              simp only at hnew
              cases res <;> simp [hnew, id_pure_snd]
          · simp; omega
          · refine List.nodup_cons.mpr ⟨?_, hnd⟩
            intro hm
            rcases hin _ hm with he | ⟨c', he, hc''⟩
            · cases cur with
              | none => cases he
              | some c0 => cases he; exact hc' (hcur _ rfl)
            · cases cur with
              | none => cases he
              | some c0 => cases he; exact hc'' (List.mem_cons_of_mem _ (hcur _ rfl))
          · intro x hx
            rcases List.mem_cons.mp hx with he | hm
            · exact .inl he
            · rcases hin _ hm with he | ⟨c', he, hc''⟩
              · exact .inr ⟨c, he, hc'⟩
              · exact .inr ⟨c', he, fun hm' => hc'' (List.mem_cons_of_mem _ hm')⟩

/-- **A listing makes at most `maxPages` requests**, whatever the server
answers. -/
theorem requests_bounded {ε : Type} (lift : ListingFailure → ε) (srv : HistoryServer ε)
    (maxPages : Nat) : (requests lift srv maxPages).length ≤ maxPages := by
  obtain ⟨new, h, hl, -⟩ := go_requests (lift := lift) (srv := srv) (maxPages := maxPages)
    maxPages none [] [] (fun _ h => by cases h)
  simp only [requests, listPages]
  rw [h]; simpa using hl

/-- **…and requests no page twice**: the first request carries no cursor,
and every later one a cursor no earlier request carried. -/
theorem requests_nodup {ε : Type} (lift : ListingFailure → ε) (srv : HistoryServer ε)
    (maxPages : Nat) : (requests lift srv maxPages).Nodup := by
  obtain ⟨new, h, -, hnd, -⟩ := go_requests (lift := lift) (srv := srv) (maxPages := maxPages)
    maxPages none [] [] (fun _ h => by cases h)
  simp only [requests, listPages]
  rw [h]; simpa using hnd

/-! ## Re-listing once -/

/-- **Call; on a refusal `relistsOn` names, re-list once and call once
more.** The retry's outcome is the call's — a second refusal is returned as
it is, never answered with a third request; a re-listing that fails ends the
call with its failure. -/
def relistOnce {m : Type → Type} [Monad m] {ε α : Type} (relistsOn : ε → Bool)
    (call : m (Except ε α)) (relist : m (Except ε Unit)) : m (Except ε α) := do
  match ← call with
  | .ok a => pure (.ok a)
  | .error e =>
    if relistsOn e then
      match ← relist with
      | .ok () => call
      | .error e' => pure (.error e')
    else pure (.error e)

/-- What a call driver does, recorded. -/
inductive Act where
  | call
  | relist
  deriving DecidableEq, Repr

/-- **A server answering from history**: each call's outcome and each
re-listing's, as functions of every act before it. -/
structure World (ε α : Type) where
  answer : List Act → Except ε α
  relisted : List Act → Except ε Unit

/-- The recording monad. -/
abbrev Recorded := StateM (List Act)

def World.call {ε α : Type} (w : World ε α) : Recorded (Except ε α) :=
  modifyGet fun h => (w.answer h, h ++ [.call])

def World.relist {ε α : Type} (w : World ε α) : Recorded (Except ε Unit) :=
  modifyGet fun h => (w.relisted h, h ++ [.relist])

/-- A call driver, over any monad. -/
abbrev Driver := ∀ {m : Type → Type} [Monad m] {ε α : Type},
  (ε → Bool) → m (Except ε α) → m (Except ε Unit) → m (Except ε α)

/-- The acts a driver performs against a world. -/
def trace (d : Driver) {ε α : Type} (relistsOn : ε → Bool) (w : World ε α) : List Act :=
  ((d (m := Recorded) relistsOn w.call w.relist).run []).2

/-- **The property: at most one re-listing and one retry, in that order** —
whatever the server answers, the acts are a prefix of call, re-list, call. -/
def AtMostOnce (d : Driver) : Prop :=
  ∀ (ε α : Type) (relistsOn : ε → Bool) (w : World ε α),
    trace d relistsOn w ∈ [[.call], [.call, .relist], [.call, .relist, .call]]

theorem relistOnce_trace {ε α : Type} (relistsOn : ε → Bool) (w : World ε α) :
    trace (fun {m} [Monad m] {ε α} => relistOnce (m := m) (ε := ε) (α := α)) relistsOn w ∈
      [[.call], [.call, .relist], [.call, .relist, .call]] := by
  simp only [trace, relistOnce, World.call, World.relist, StateT.run_bind, StateT.run_modifyGet,
    id_bind, id_pure]
  cases w.answer [] with
  | ok a => simp [id_pure_snd]
  | error e =>
    simp only
    cases relistsOn e with
    | false => simp [id_pure_snd]
    | true =>
      simp only [ite_true]
      simp only [StateT.run_bind, StateT.run_modifyGet, id_bind, id_pure, List.nil_append]
      split <;> simp [StateT.run_modifyGet, id_pure]

/-- **It re-lists exactly when the first refusal is one `relistsOn` names.** -/
theorem relistOnce_relists_iff {ε α : Type} (relistsOn : ε → Bool) (w : World ε α) :
    Act.relist ∈ trace (fun {m} [Monad m] {ε α} => relistOnce (m := m) (ε := ε) (α := α)) relistsOn w ↔
      ∃ e, w.answer [] = .error e ∧ relistsOn e = true := by
  simp only [trace, relistOnce, World.call, World.relist, StateT.run_bind, StateT.run_modifyGet,
    id_bind, id_pure]
  cases w.answer [] with
  | ok a => simp [id_pure_snd]
  | error e =>
    simp only
    cases hr : relistsOn e with
    | false => simp [hr, id_pure_snd]
    | true =>
      simp only [ite_true]
      simp only [StateT.run_bind, StateT.run_modifyGet, id_bind, id_pure, List.nil_append]
      split <;> simp [hr, StateT.run_modifyGet, id_pure]

/-! ### With teeth: the client that retries for as long as it is refused -/

/-- Re-list and retry while the server refuses with a code `relistsOn` names,
`fuel` times at most — Lean's totality asks for a bound; the client this is
has none in spirit, and is refuted at every bound past one
(`untilAccepted_refuted`). -/
def untilAccepted.go {m : Type → Type} [Monad m] {ε α : Type} (relistsOn : ε → Bool)
    (call : m (Except ε α)) (relist : m (Except ε Unit)) : Nat → m (Except ε α)
  | 0 => call
  | n + 1 => do
    match ← call with
    | .ok a => pure (.ok a)
    | .error e =>
      if relistsOn e then
        match ← relist with
        | .ok () => untilAccepted.go relistsOn call relist n
        | .error e' => pure (.error e')
      else pure (.error e)

/-- **The plausible wrong driver**: "keep re-listing until the server takes
the call" — what a client does that treats the re-listing as a cure rather
than a check. Against a server that refuses every call, it never stops. -/
def untilAccepted (fuel : Nat) : Driver := fun relistsOn call relist =>
  untilAccepted.go relistsOn call relist fuel

/-- The world that refuses every call and lists without complaint. -/
def refusing : World Unit Unit := ⟨fun _ => .error (), fun _ => .ok ()⟩

theorem untilAccepted_go_trace :
    ∀ (n : Nat) (h : List Act),
      ((untilAccepted.go (m := Recorded) (fun _ : Unit => true) refusing.call refusing.relist n).run h).2 =
        h ++ (List.replicate n [Act.call, .relist]).flatten ++ [.call]
  | 0, h => by simp [untilAccepted.go, World.call, StateT.run_modifyGet, id_pure]
  | n + 1, h => by
    simp only [untilAccepted.go, World.call, World.relist, StateT.run_bind, StateT.run_modifyGet,
      id_bind, id_pure, refusing, ite_true]
    have ih := untilAccepted_go_trace n (h ++ [.call, .relist])
    simp only [World.call, World.relist, refusing] at ih
    simp [ih, List.replicate_succ]

/-- **At every bound past one, it re-lists more than once.** -/
theorem untilAccepted_refuted (n : Nat) (hn : 2 ≤ n) : ¬ AtMostOnce (untilAccepted n) := by
  intro h
  have hm := h Unit Unit (fun _ => true) refusing
  have ht : trace (untilAccepted n) (fun _ : Unit => true) refusing =
      (List.replicate n [Act.call, .relist]).flatten ++ [.call] := by
    simpa [trace, untilAccepted] using untilAccepted_go_trace n []
  rw [ht] at hm
  have : 5 ≤ ((List.replicate n [Act.call, .relist]).flatten ++ [Act.call]).length := by
    simp [List.length_flatten]; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with he | he | he <;> rw [he] at this <;> simp at this

/-- **At most one re-listing and one retry, with teeth**: `relistOnce`
satisfies it, whatever the server answers; the driver that retries for as
long as it is refused does not (here with a bound of a thousand). -/
def relistOnceSpec : Formality.Spec Driver where
  prop := AtMostOnce
  impl := fun {m} [Monad m] {ε α} => relistOnce (m := m) (ε := ε) (α := α)
  satisfies := fun _ _ relistsOn w => relistOnce_trace relistsOn w
  counter := untilAccepted 1000
  rejects := untilAccepted_refuted _ (by decide)

end Listing

end Mcp
