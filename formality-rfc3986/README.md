# formality-rfc3986

RFC 3986 URIs as typed values that are parsed once and proved against the
RFC's own grammar: Appendix A's ABNF is written down as data, the parser is
proved to accept exactly that grammar's language, and reference resolution
(§5.2) and normalization (§6.2) are proved to stay inside it. The second rung
of the standards ladder, under every package that handles a URL.

## What it is

RFC 3986, *Uniform Resource Identifier (URI): Generic Syntax*, as typed
values that are parsed once and proved against the RFC's own grammar.
Appendix A, "Collected ABNF for URI", is written down **as data**, rule for
rule, and is the single source of what a URI is: the parser is proved to
accept exactly that grammar's language, every typed value renders back into
it, and the operations on URIs are proved to stay inside it.

What it covers:

* **The grammar** (`Rfc3986.Abnf`, `Rfc3986.Grammar`): ABNF (RFC 5234) with a
  meaning (`Abnf.Lang`) and a decision procedure proved sound and complete
  against it; Appendix A as values of that type.
* **Typed references, parsed once** (`Rfc3986.Reference`): `UriReference`
  (§4.1), `Uri` (§3, has a scheme), `AbsoluteUri` (§4.3, no fragment) and
  `RelativeRef` (§4.2, no scheme), each with `parse? : String → Option _` and
  `toString`, and component accessors (`scheme`, `authority`, `path`, `query`,
  `fragment`; `host`, `port?`, `hostKind` on an authority), proved to
  recompose to the string and to be its only valid reading
  (`Rfc3986.UriReference.toString_accessors`, `Rfc3986.UriReference.accessors_unique`).
* **Percent-encoding** (`Rfc3986.Percent`, §2.1, §2.4, §2.5): upper-case
  triplets, UTF-8 text encoding, a strict decoder, and a text decoder that
  refuses octet 0.
* **Reference resolution** (`Rfc3986.Resolve`, §5.2) transcribed step for step
  from the RFC's pseudocode, **strict** (a reference's scheme is never
  ignored), and recomposition (§5.3).
* **Normalization** (`Rfc3986.Normalize`, §6.2.2): case, percent-encoding and
  dot-segment normalization, proved idempotent; scheme-based normalization
  (§6.2.3) for default ports the caller supplies; path predicates for readers
  that must agree with one that does not normalize.
* **Dereference checks** (`Rfc3986.Dereference`, §3.2.2, §7.2, §7.4, §7.5):
  hosts as numeric values (IPv4 as a 32-bit number, IPv6 as a 128-bit
  number), and `Uri.dereference`, which refuses an IPvFuture host, a password
  in the userinfo, and a well-known port other than the scheme's own unless a
  `PortPolicy` lists it, and hands back the path and query as written.
* **Every example in the RFC** (`Rfc3986.Examples`): the 42 resolution
  examples of §5.4, the two traces of §5.2.4 and the normalization examples
  of §6.2, each a theorem evaluated by the kernel.

The library imports nothing but Lean core. The test suite additionally uses
formality-core's harness and `Formality.Spec`. The package names no scheme:
a scheme's default port is always the caller's argument.

## Guarantees

| Guarantee | Theorem / Spec | File |
|---|---|---|
| The ABNF recognizer is sound and complete: it accepts a string exactly when the string is in the rule's language (for every rule whose repetitions have non-nullable bodies, decided per rule by the kernel) | `Rfc3986.Abnf.accepts_iff` (from `Rfc3986.Abnf.run_sound`, `Rfc3986.Abnf.run_complete`) | `Rfc3986/Abnf.lean` |
| Splitting the recomposition of valid components gives them back (`parse ∘ render = id`) | `Rfc3986.Components.split_toChars` | `Rfc3986/Syntax.lean` |
| Whatever the splitter returns recomposes to the string it was given (`render ∘ parse = id` on what parses) | `Rfc3986.Components.toChars_split` | `Rfc3986/Syntax.lean` |
| A string is in the language of `URI-reference` exactly when it is the recomposition of valid components | `Rfc3986.Components.Valid.lang`, `Rfc3986.Components.exists_of_lang` | `Rfc3986/Syntax.lean` |
| The parser accepts exactly the grammar: a string parses iff it is in `URI-reference` (likewise `URI`, `absolute-URI`, `relative-ref` for the other three types) | `Rfc3986.UriReference.parse?_isSome_iff`, `Rfc3986.Uri.parse?_isSome_iff`, `Rfc3986.AbsoluteUri.parse?_isSome_iff`, `Rfc3986.RelativeRef.parse?_isSome_iff` | `Rfc3986/Reference.lean` |
| What parses renders back to the same string, and rendering then parsing gives the same value | `Rfc3986.UriReference.toString_parse?`, `Rfc3986.UriReference.parse?_toString` | `Rfc3986/Reference.lean` |
| Every value renders into its rule's language | `Rfc3986.UriReference.lang_toString` | `Rfc3986/Reference.lean` |
| The parser accepts exactly the grammar, and rejects a regular-expression splitter that accepts `a b` | `Rfc3986Test.validatesSpec` | `test/Rfc3986Test.lean` |
| Percent-decoding undoes percent-encoding, whatever characters are kept | `Rfc3986.Percent.decode_encode` | `Rfc3986/Percent.lean` |
| Text encoded by `encodeText` is in the language of every component admitting `*( unreserved / pct-encoded )` | `Rfc3986.Percent.encode_unreserved_lang` | `Rfc3986/Percent.lean` |
| A component whose decoding contains octet 0 has no text (§7.3) | `Rfc3986.Percent.decodeText_nul` | `Rfc3986/Percent.lean` |
| §5.2's target is a valid URI exactly when it is not an authority-less path beginning with `//`; the typed resolution is total — that one case is written with a `/.` prefix (a declared choice, U2), whose path means §5.2's after remove_dot_segments, and the target parses back as itself | `Rfc3986.Components.resolve_valid_iff`, `Rfc3986.AbsoluteUri.resolve`, `Rfc3986.AbsoluteUri.resolve_eq_rfc`, `Rfc3986.AbsoluteUri.resolve_path`, `Rfc3986.AbsoluteUri.parse_resolve` | `Rfc3986/Resolve.lean` |
| Strict resolution keeps a reference's scheme and authority, and rejects the non-strict resolver the RFC permits (which turns `http:g` into `http://a/b/c/g`) | `Rfc3986Test.strictSpec` | `test/Rfc3986Test.lean` |
| remove_dot_segments is idempotent | `Rfc3986.removeDotSegments_idem` | `Rfc3986/Resolve.lean` |
| Syntax-based normalization is idempotent: a normal form normalizes to itself; likewise scheme-based normalization | `Rfc3986.Uri.normalize?_idem`, `Rfc3986.Uri.normalizeScheme?_idem` | `Rfc3986/Normalize.lean` |
| `normalUpToCase` holds exactly when §6.2.2 changes a path by nothing but hex case | `Rfc3986.Normalize.normalUpToCase_iff` | `Rfc3986/Normalize.lean` |
| A dereferenced URI has no IPvFuture host, no password, and a port that is the scheme's own, not well-known, or listed by the policy; its request target is a contiguous piece of the URI as written | `Rfc3986.Uri.dereference_ok`, `Rfc3986.Uri.dereference_ipvFuture`, `Rfc3986.Uri.dereference_password`, `Rfc3986.Uri.dereference_wellKnown`, `Rfc3986.Uri.pathAndQuery_infix` | `Rfc3986/Dereference.lean` |
| Every §5.4 example, by the kernel (23 normal, 19 abnormal, the last one strict: `"http:g" = "http:g"`) | `Rfc3986.Examples.normal_01` … `Rfc3986.Examples.normal_23`, `Rfc3986.Examples.abnormal_01` … `Rfc3986.Examples.abnormal_19` | `Rfc3986/Examples.lean` |
| §5.2.4's two traces and §6.2's normalization examples | `Rfc3986.Examples.trace_1`, `Rfc3986.Examples.trace_2`, `Rfc3986.Examples.normalize_6_2_2_b`, `Rfc3986.Examples.normalize_6_2_3` | `Rfc3986/Examples.lean` |

All example theorems are `decide +kernel`; nothing in the library uses
`native_decide`, so no compiled code is trusted by any theorem.

## Axioms

`#print axioms`, run on the exported tree of the first release (Lean v4.35.0) from a plain file importing Rfc3986:

```
'Rfc3986.Abnf.accepts_iff' depends on axioms: [propext, Quot.sound]
'Rfc3986.UriReference.parse?_isSome_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rfc3986.UriReference.parse?_toString' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rfc3986.Components.resolve_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rfc3986.Uri.normalize?_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rfc3986.Examples.abnormal_19' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`propext`, `Classical.choice` and `Quot.sound` are Lean's three standard axioms; nothing here rests on `sorryAx`, on an axiom `native_decide` adds (Lean 4.35 adds one per use, named `<theorem>._native.native_decide.ax_…`) or on an axiom of the package's own.

**Trust surface.** The project's audit, over the `Rfc3986` library and the
`Rfc3986.` namespace, measured a trust surface of **0** — *"no extern, no
opaque, no axiom"* — and set the floors at 1259 audited declarations and 582
theorems (first measurement, 2026-10-23).

## The honest wall

* **The compiler is not the kernel.** The theorems are about the definitions;
  the compiled parser, resolver and normalizer are trusted to implement them.
  The test suite runs the §5.4 examples, the accept and refuse lists, the
  normalization cases and the dereference checks through the compiled entry
  points.
* **That normalization never fails is not proved.** `Uri.normalize?` returns
  `none` exactly when the normalized components are not a URI. The one known
  cause — an authority-less path that remove_dot_segments turns `//`-initial
  (`a:/..//`) — is gone since 2026-11-17 (the `/.` guard, below). What remains
  unproved is that percent-normalization and case-folding keep every component
  in its grammar; until it is, `normalize?` stays an `Option` (resolution is
  total: `Rfc3986.AbsoluteUri.resolve`).
* **§5.2's target is not always a URI, and the RFC is silent on it — a
  declared choice.** Base `s:/a/b` with reference `..//c` gives the path `//c`
  with no authority, whose recomposition `s://c` would read back with
  authority `"c"`. Since 2026-11-17 (Kasper's decision; finding U2,
  from the differential farm) such a path is written with a `/.`
  prefix, `s:/.//c`, as the WHATWG URL Standard and uriparser write it, in
  both resolution and normalization; before, both returned `none`. The prefix
  is a dot-segment remove_dot_segments takes away again
  (`removeDotSegments_dotGuardPath`), so it is the one place a normal form
  keeps a dot-segment, against §6.2.2.3's "should remove" — removing it gives
  a different URI. A server that refuses request paths holding a dot-segment
  (`Normalize.hasDotSegment`) refuses such a normal form too.
* **Host values: the shape is proved, the reading by example.**
  `Authority.hostValue` computes IPv4 and IPv6 hosts as numbers so that a
  filter cannot compare spellings (§7.4). Proved for every string of the
  grammar (`Rfc3986.IpValue`): an `IPv4address` is a 32-bit number, an
  `IPv6address` is exactly eight 16-bit words in any of its nine forms, so a
  128-bit number, and two IPv6 hosts with the same value have the same eight
  words (`Rfc3986.ipv6Words_spec`, `Rfc3986.ipv6Value_inj`). That those words are
  the ones RFC 4291 §2.2 means (`1::2` is `1:0:0:0:0:0:0:2`) is shown by
  kernel-checked examples (`Rfc3986.Dereference.ipv6_loopback_spellings`,
  `Rfc3986.Dereference.ip_values`) and tests, not by a general theorem.
* **No equivalence theorem beyond normalization.** §6 defines equivalence by
  comparison ladders; this library implements the syntax-based and
  scheme-based rungs and proves them idempotent, and proves no statement that
  two references "identify the same resource", which is not a syntactic fact.
* **Scope.** URIs only, US-ASCII only: no IRIs (RFC 3987), no IDNA, no
  scheme-specific syntax; a non-ASCII character is refused. Percent-decoding
  is many-to-one (`%41` and `'A'` both decode to 0x41) and has no inverse, which
  is §2.4's warning; components are compared only after normalization, never
  by re-encoding a decoded value.
* **Performance is neither bounded nor measured.** The ABNF recognizer is a
  backtracking recognizer that keeps every alternative remainder; its
  repetition is bounded by fuel (the input's length + 1) so that the kernel
  can evaluate it, and `run_complete` proves the fuel always suffices. No
  complexity bound is proved and no timing has been recorded; the suite
  checks only that a URL of several thousand characters parses and round
  trips.
* **A failing kernel decision over this parser can exhaust memory.** In Lean
  4.35, when `decide +kernel` fails, the elaborator explains the failure by
  re-reducing the decision with `whnf`, which over this parser was measured
  passing 16 GB on a 22-character literal. Downstream code that states a
  kernel decision about the parser that may be false should use
  formality-core's `by kernel_decide`, which reports the kernel's error and
  stops. This library's own examples use `decide +kernel` (it imports nothing
  but Lean core), and are the same hazard if one of them ever turns false.
* **Clauses binding an application are only partly here.** Requirements on
  whoever *uses* a URI (§7.2, §7.3, §7.4, §7.5) are stated here as functions
  and theorems (`Uri.dereference`, `Percent.decodeText`, `hostValue`); that a
  given server or client actually calls them is a property of that program.
* **The mutation evidence is partial.** Three `Formality.Spec`s show the
  parser's, the resolver's and the percent-encoder's properties reject a
  plausible wrong implementation, and `tool/mutations.sh` replays the
  mutants a 2026-11-14 scan found surviving, each with the theorem that now
  refuses it. The scan's other survivors (in the recognizer and the
  normalizer) are not yet addressed.

## Standards

* [RFC 3986](https://www.rfc-editor.org/rfc/rfc3986), *Uniform Resource
  Identifier (URI): Generic Syntax*: §2 (characters, percent-encoding),
  §3 (components), §4 (reference kinds), §5.2–§5.4 (resolution,
  recomposition, examples), §6.2.2–§6.2.3 (syntax- and scheme-based
  normalization), §7.2–§7.5 (security considerations for dereferencers),
  Appendix A (the collected ABNF), Appendix B (the component split).
* [RFC 5234](https://www.rfc-editor.org/rfc/rfc5234), *Augmented BNF for
  Syntax Specifications: ABNF*: the operators Appendix A uses (§2.3, §3.1,
  §3.2, §3.4, §3.6–§3.8) and the core rules `ALPHA`, `DIGIT`, `HEXDIG`
  (Appendix B.1). Not a general ABNF library: no prose values, incremental
  alternatives, rule names as data or recursion.

Coverage, clause by clause (2026-11-11): of 57 clauses, **51 are PROVED**,
4 are NOT-PROVABLE and 2 are N/A; none is missing. Counted by finer
requirement, 152 of 195 are PROVED, 21 NOT-PROVABLE and 22 N/A. The four NOT-PROVABLE clauses bind an application in ways no theorem
here can state: that a server decodes only after splitting, that security
checks run after decoding, care with file-system back ends (§7.3), and the
requirements on authors, browsers and other client software, and operators. The two N/A clauses are
requirements on scheme specifications, IDNA and URIs in running text, and
§3.2.2's rule that implementations must not write a version flag on IPv4
and IPv6 literals, which binds producers of IP literals; no producer here
writes one. Five PROVED clauses are
graded *weak* (6.1, 3.1 scheme errors, 3.2.2 host producers, 7.2
no-decoding-on-the-wire, 7.3 NUL) and one is mixed (7.2 ports): what they
require of a whole system partly lies in the programs that use this
library.

## Building and testing

```
lake build
lake exe rfc3986test
```

`lake build` builds the library and the suite (both are default targets) and
checks every theorem, including the kernel-evaluated examples.

`lake exe rfc3986test` runs, as compiled code: the 42 §5.4 examples; 24 references
that must parse and round-trip, and 18 that must be refused, each with its
reason (a space, an unterminated IP literal, two `@`, a bad or truncated
percent-encoding, a non-ASCII character, nine IPv6 groups, two `::`, and
others); the four reference types' distinctions; host kinds and ports;
resolution's non-URI edge case and normalization (including idempotence on
three inputs); percent-encoding and text decoding (`%00` and non-UTF-8 octets
refused); the dereference checks; dot-segment and encoded-unreserved
predicates over plain and percent-encoded spellings and near misses; and a
long URL. It needs nothing beyond the toolchain.

## Depending on it

`formality-rfc3986` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.5.0`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-rfc3986"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.5.0"
subDir = "formality-rfc3986"
```

or in a `lakefile.lean`:

```lean
require «formality-rfc3986» from git "https://github.com/kmrasmussen/formality" @ "v0.5.0" / "formality-rfc3986"
```

It requires `formality-core`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
