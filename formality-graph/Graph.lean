-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Graph.Basic
public import Graph.Edge
public import Graph.Rank
public import Graph.Dag
public import Graph.Spec
public import Graph.Partial
public import Graph.Walk
public import Graph.Load
public import Graph.Decide

public section
@[expose] section

/-!
# formality-graph

Finite directed graphs (`Graph.Digraph`), DAGs whose acyclicity is a field
(`Graph.Dag`), and graphs queried one node at a time that may answer
"unknown" (`Graph.Partial`), bridged by `Digraph.toPartial`. Each module's
docstring states what it proves, and where a guarantee stops.
-/
