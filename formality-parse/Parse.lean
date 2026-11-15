-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Parse.Core
public import Parse.Stream
public import Parse.Bytes.Theory
public import Parse.Bytes.Ascii
public import Parse.Bytes.Utf8
public import Parse.Bytes.Decimal
public import Parse.Theory
public import Parse.Laws
public import Parse.RoundTrip
public import Parse.RoundTrip.Greedy
public import Parse.Distinct
public import Parse.Text

/-!
# formality-parse — total, proof-carrying parser combinators

The package's umbrella and census root. Since the parse split (FP-ntxf3cpe,
2026-11-14) every file of the package is a `module` and this one imports them
all: the parser type indexed by consumption (`Parse.Core`), its theory
(`Parse.Theory`), the round-trip vocabulary (`Parse.RoundTrip`,
`Parse.RoundTrip.Greedy`), streaming tokenisation (`Parse.Stream`), the byte
and decimal facts (`Parse.Bytes.*`), the one repeat detector
(`Parse.Distinct`) and the text layer (`Parse.Text`). The standards built on
it are their own packages: formality-rfc8259, -rfc6901, -rfc9110, -rfc9112,
-rfc6265, -http-auth, -url, -event-stream.
-/
