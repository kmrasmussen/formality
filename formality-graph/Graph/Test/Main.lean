-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Check
public import Graph.Decide
public import Graph.Load

public section
@[expose] section

/-!
# `Graph.Test.Main` — runtime checks of the DAG operations

The theorems say what the operations MEAN; these check that the compiled code
does it on concrete graphs (the theorems are about the definitions, and the
compiler is trusted to run them), and pin the exact refusals — which node, which
cycle — that a caller shows a person.
-/

open Check Graph

/-- Build a DAG from string nodes and edges, failing loudly. -/
def build (nodes : List String) (edges : List (String × String)) : Except String (Dag String) :=
  (Dag.ofLists nodes edges).mapError (fun e => reprStr e)

def okOr {α} (e : Except String α) (k : α → CheckM Unit) (name : String) : CheckM Unit :=
  match e with
  | .ok a => k a
  | .error m => failWith name m

/-- The diamond `top → left, top → right, left → base, right → base`. -/
def diamond : Except String (Dag String) :=
  build ["base", "left", "right", "top"]
    [("left", "base"), ("right", "base"), ("top", "left"), ("top", "right")]

def nodeSuite : CheckM Unit := do
  let d := (Dag.empty : Dag String)
  match d.addNode "a" [] with
  | .error e => failWith "add a root" (reprStr e)
  | .ok d =>
    pass "add a root"
    checkEq "the root has no dependencies" (d.out "a") []
    match d.addNode "a" [] with
    | .error (.duplicate "a") => pass "a duplicate node is refused, by name"
    | r => failWith "duplicate" (reprStr (r.map (·.nodes)))
    match d.addNode "b" ["a", "zzz"] with
    | .error (.unknownDependency "b" "zzz") => pass "an unknown dependency is refused, naming it"
    | r => failWith "unknown dependency" (reprStr (r.map (·.nodes)))
    match d.addNode "b" ["a", "a"] with
    | .ok d' => checkEq "a repeated dependency is stored once" (d'.out "b") ["a"]
    | .error e => failWith "repeated dependency" (reprStr e)

def edgeSuite : CheckM Unit := do
  okOr (build ["c", "b", "a"] [("b", "c"), ("a", "b")]) (name := "build a → b → c") fun d => do
    pass "build a → b → c"
    match d.addEdge "c" "a" with
    | .error (.cycle p) => checkEq "c → a is refused with the cycle it closes" p ["c", "a", "b", "c"]
    | r => failWith "c → a must be refused" (reprStr (r.map (·.nodes)))
    match d.addEdge "a" "a" with
    | .error (.cycle p) => checkEq "a self-loop is a one-node cycle" p ["a", "a"]
    | r => failWith "self-loop must be refused" (reprStr (r.map (·.nodes)))
    match d.addEdge "a" "c" with
    | .ok d' =>
      pass "the redundant a → c is accepted (it closes no cycle)"
      checkEq "  …and a now has both dependencies" (d'.out "a") ["b", "c"]
    | .error e => failWith "a → c must be accepted" (reprStr e)
    match d.addEdge "a" "nope" with
    | .error (.unknownNode "nope") => pass "an edge to an unknown node is refused, naming it"
    | r => failWith "unknown endpoint" (reprStr (r.map (·.nodes)))
    match d.addEdge "b" "c" with
    | .ok d' => checkEq "re-adding an existing edge changes nothing" (d'.out "b") ["c"]
    | .error e => failWith "existing edge" (reprStr e)
    -- After removing b → c, the edge c → a no longer closes a cycle.
    let d2 := d.removeEdge "b" "c"
    checkEq "removeEdge removes it" (d2.out "b") []
    match d2.addEdge "c" "a" with
    | .ok d3 =>
      pass "with b → c gone, c → a is accepted"
      check "  …and now c reaches b through a" (d3.reaches "c" "b")
      check "  …and b no longer reaches c" (!d3.reaches "b" "c")
    | .error e => failWith "c → a after removal" (reprStr e)

def closureSuite : CheckM Unit := do
  okOr diamond (name := "build the diamond") fun d => do
    pass "build the diamond"
    checkEq "top's dependencies, transitively" (d.dependencies "top") ["base", "left", "right"]
    checkEq "base's dependents, transitively" (d.dependents "base") ["left", "right", "top"]
    checkEq "left's dependencies" (d.dependencies "left") ["base"]
    check "reaches is reflexive" (d.reaches "left" "left")
    check "siblings do not reach each other" (!d.reaches "left" "right" && !d.reaches "right" "left")
    checkEq "depths" (["base", "left", "right", "top"].map d.depth) [0, 1, 1, 2]
    checkEq "levels" d.levels [(0, ["base"]), (1, ["left", "right"]), (2, ["top"])]
    match d.addEdge "base" "top" with
    | .error (.cycle p) =>
      check "closing the diamond names a real path back" (p.head? == some "base" && p.getLast? == some "base")
    | r => failWith "base → top must be refused" (reprStr (r.map (·.nodes)))

def loadSuite : CheckM Unit := do
  match Dag.ofLists ["a", "b"] [("a", "b"), ("b", "a")] with
  | .error (.edge "b" "a" (.cycle _)) => pass "a stored cycle is refused at the edge that closes it"
  | r => failWith "stored cycle" (reprStr (r.map (·.nodes)))
  match Dag.ofLists ["a"] [("a", "ghost")] with
  | .error (.edge "a" "ghost" (.unknownNode "ghost")) => pass "a dangling stored edge is refused"
  | r => failWith "dangling edge" (reprStr (r.map (·.nodes)))
  match Dag.ofLists ["a", "a"] [] with
  | .error (.node (.duplicate "a")) => pass "a duplicated stored node is refused"
  | r => failWith "duplicate stored node" (reprStr (r.map (·.nodes)))
  -- Edges arriving in an order where a later edge's source was a sink earlier.
  match Dag.ofLists ["x", "y", "z"] [("x", "y"), ("y", "z"), ("x", "z")] with
  | .ok d => checkEq "any edge order loads an acyclic store" (d.dependencies "x") ["y", "z"]
  | .error e => failWith "acyclic store" (reprStr e)

/-- `ofListsFast` against `ofLists` — the differential check of `Graph.Load`.
The theorem says the GRAPHS and the REFUSALS agree; this checks the compiled
code on every refusal kind `loadSuite` pins, a diamond, a chain with
shortcuts in an awkward edge order, and that every query answers alike
although the rank certificates differ. -/
def fastLoadSuite : CheckM Unit := do
  let cases : List (String × List String × List (String × String)) :=
    [ ("a stored cycle", ["a", "b"], [("a", "b"), ("b", "a")])
    , ("a longer cycle", ["a", "b", "c"], [("a", "b"), ("b", "c"), ("c", "a")])
    , ("a dangling edge", ["a"], [("a", "ghost")])
    , ("a dangling source", ["a"], [("ghost", "a")])
    , ("a duplicate node", ["a", "a"], [])
    , ("a self-loop", ["a"], [("a", "a")])
    , ("the diamond", ["base", "left", "right", "top"],
        [("left", "base"), ("right", "base"), ("top", "left"), ("top", "right")])
    , ("edges in a late order", ["x", "y", "z", "w"], [("x", "y"), ("y", "z"), ("x", "z"), ("w", "x"), ("w", "z")])
    , ("a 60-chain with shortcuts", (List.range 60).map toString,
        ((List.range 59).map fun i => (toString (i + 1), toString i))
          ++ (List.range 30).map fun i => ("59", toString i)) ]
  for (name, ns, es) in cases do
    match Dag.ofListsFast ns es, Dag.ofLists ns es with
    | .error e₁, .error e₂ => checkEq s!"{name}: the same refusal" (reprStr e₁) (reprStr e₂)
    | .ok d₁, .ok d₂ =>
      let same := d₁.nodes == d₂.nodes
        && ns.all (fun a => d₁.out a == d₂.out a && d₁.depth a == d₂.depth a
          && d₁.dependencies a == d₂.dependencies a && d₁.dependents a == d₂.dependents a
          && d₁.dependenciesFast a == d₂.dependencies a
          && ns.all fun b => d₁.reaches a b == d₂.reaches a b && d₁.path? a b == d₂.path? a b)
        && d₁.levels == d₂.levels
      check s!"{name}: every query agrees" same
    | r₁, r₂ =>
      failWith s!"{name}: one accepted, one refused"
        s!"{reprStr (r₁.map (·.nodes))} vs {reprStr (r₂.map (·.nodes))}"
  -- The checked path really is taken (not the fallback): its ranks are depths.
  match Dag.ofListsFast ["x", "y", "z"] [("x", "y"), ("y", "z"), ("x", "z")] with
  | .ok d => checkEq "the fast path's ranks are longest-path depths" (["x", "y", "z"].map d.rank) [2, 1, 0]
  | .error e => failWith "fast path" (reprStr e)

/-- A 300-node chain and every shortcut edge from the top: the rank table must
keep each operation independent of history (see `Graph.Dag`'s header). -/
def scaleSuite : CheckM Unit := do
  let n := 300
  let names := (List.range n).map toString
  let edges := (List.range (n - 1)).map fun i => (toString (i + 1), toString i)
  okOr (build names edges) (name := "build a 300-chain") fun d => do
    pass "build a 300-chain"
    check "the top reaches the bottom" (d.reaches (toString (n - 1)) "0")
    checkEq "depth of the top" (d.depth (toString (n - 1))) (n - 1)
    let mut d := d
    let mut ok := true
    for i in [0:50] do
      match d.addEdge (toString (n - 1)) (toString i) with
      | .ok d' => d := d'
      | .error _ => ok := false
    check "fifty shortcut edges from the top are accepted" ok
    match d.addEdge "0" (toString (n - 1)) with
    | .error (.cycle p) => checkEq "and the closing edge is refused with a 301-node cycle" p.length 301
    | r => failWith "closing edge" (reprStr (r.map (·.nodes.length)))

/-- A history as a partial graph: `head → mid → root`, plus `side → mid`.
`shallow` is the same history read from a clone whose boundary is `mid`. -/
def full : String → Option (List String)
  | "head" => some ["mid"] | "side" => some ["mid"] | "mid" => some ["root"]
  | "root" => some [] | _ => none
def shallow : String → Option (List String)
  | "mid" => none | s => full s

def verdict (v : Partial.Verdict next a b) : String :=
  match v with
  | .reaches _ => "reaches" | .unreachable _ => "unreachable" | .unknown w => s!"unknown: {w}"

def partialSuite : CheckM Unit := do
  checkEq "full: head reaches root" (verdict (Partial.decideReach full "head" "root" 100)) "reaches"
  checkEq "full: head does not reach side" (verdict (Partial.decideReach full "head" "side" 100))
    "unreachable"
  checkEq "shallow: head still reaches mid (positive answers survive)"
    (verdict (Partial.decideReach shallow "head" "mid" 100)) "reaches"
  checkEq "shallow: head vs root is UNKNOWN, not no"
    (verdict (Partial.decideReach shallow "head" "root" 100))
    "unknown: a node's successors are unknown"
  checkEq "shallow: head vs side is unknown too — side might lie beyond the boundary"
    (verdict (Partial.decideReach shallow "head" "side" 100))
    "unknown: a node's successors are unknown"
  checkEq "a budget of 1 is reported, not read as no"
    (verdict (Partial.decideReach full "head" "root" 1)) "unknown: the step budget ran out"
  -- the bridge, on the diamond: the Digraph and its partial view agree
  okOr diamond (name := "diamond") fun d => do
    let g := d.graph.toPartial
    for a in d.nodes do
      for b in d.nodes do
        let v := (Partial.decideReach g a b 100).toOption
        if v != some (d.reaches a b) then
          failWith s!"toPartial agrees with Dag.reaches on {a} → {b}" s!"{v}"
    pass "toPartial agrees with Dag.reaches on all 16 pairs of the diamond"
    checkEq "an unlisted node is unknown in the partial view, not a root"
      (verdict (Partial.decideReach g "zzz" "base" 100)) "unknown: a node's successors are unknown"

/-- `Digraph.reaches` decides reachability with no rank — so on a graph WITH a
cycle (a preorder's generators may imply each other), and agrees with the
rank-bounded `Dag.reaches` wherever both apply. -/
def decideSuite : CheckM Unit := do
  let g := Digraph.ofPairs [("admin", "write"), ("write", "read"), ("write", "admin"), ("audit", "read")]
  check "admin reaches read through write" (g.reaches "admin" "read")
  check "on the cycle, write reaches admin and admin reaches write"
    (g.reaches "write" "admin" && g.reaches "admin" "write")
  check "read reaches nothing above it" (!g.reaches "read" "write" && !g.reaches "read" "audit")
  check "siblings: audit does not reach write" (!g.reaches "audit" "write")
  check "every node reaches itself, listed or not" (g.reaches "read" "read" && g.reaches "zzz" "zzz")
  checkEq "each source is listed once" (Digraph.ofPairs [("a", "b"), ("a", "c")]).nodes ["a"]
  checkEq "and keeps every target" ((Digraph.ofPairs [("a", "b"), ("a", "c")]).out "a") ["b", "c"]
  okOr diamond (name := "diamond") fun d => do
    for a in d.nodes do
      for b in d.nodes do
        if d.graph.reaches a b != d.reaches a b then
          failWith s!"Digraph.reaches agrees with Dag.reaches on {a} → {b}" s!"{d.graph.reaches a b}"
    pass "Digraph.reaches agrees with Dag.reaches on all 16 pairs of the diamond"

def main : IO UInt32 :=
  Check.main "formality-graph"
    [ ("adding nodes", nodeSuite)
    , ("adding and removing edges", edgeSuite)
    , ("dependencies, dependents, depth", closureSuite)
    , ("loading untrusted rows", loadSuite)
    , ("loading fast, differentially", fastLoadSuite)
    , ("scale", scaleSuite)
    , ("partial graphs: unknown is not no", partialSuite)
    , ("reachability on any finite digraph", decideSuite) ]
