# formality-rfc9112

RFC 9112 HTTP/1.1 message syntax for Lean 4, on formality-parse's total
combinators: request and response heads, message framing as one function that
refuses every Content-Length/Transfer-Encoding ambiguity instead of resolving
it (the request-smuggling class), chunked bodies with trailers, obs-fold
unfolding for responses, request rendering, a streaming `Feeder`, and resource
caps.

## Guarantees

| Guarantee | Theorem / Spec | File |
|---|---|---|
| `Content-Length` beside `Transfer-Encoding` is refused, whatever either value says. | `Rfc9112.framing_rejects_cl_te` | `Rfc9112.lean` |
| A parsed head stores the one framing its headers determine, so two callers cannot compute it twice and disagree. | `Rfc9112.responseHead_framing_unique`, `Rfc9112.requestHead_framing_unique` | `Rfc9112.lean` |
| Every reader that picks any `Content-Length` line computes the same length. *Spec* counter: the lenient proxy that believes the first line. | `Rfc9112.framing_contentLength_every`, `Rfc9112.Framing.framingSpec` | `Rfc9112.lean`, `Rfc9112/KernelChecked.lean` |
| The refusal only narrows RFC 9112 §6.3's own reading. | `Rfc9112.Framing.framing_refines_transferEncodingWins` | `Rfc9112/Framing.lean` |
| Every chunked body of the grammar decodes: `1*HEXDIG` sizes with leading zeros, extensions, a last chunk of any run of `0`s, a trailer section. | `Rfc9112.Chunked.decodeChunked_wireZ` | `Rfc9112/Chunked.lean` |
| A response head with obs-folds is read with each replaced by SP (§5.2's user-agent MUST), at unchanged body offsets. | `Rfc9112.parseResponseHead_folded` | `Rfc9112/Response.lean` |
| A completed or failed streaming parse is absorbing. | `Rfc9112.finish_terminal_stable` | `Rfc9112.lean` |
| A CONNECT request is read with no content (RFC 9110 §9.3.6); one carrying content is refused, never framed by its fields. *Spec* counter: the reader that frames a CONNECT by its fields alone. | `Rfc9112.parseRequestHead_connect_noContent`, `Rfc9112.parseRequestHead_connect_content`, `Rfc9112.connectSpec` | `Rfc9112.lean`, `Rfc9112/KernelChecked.lean` |
| One empty line before the request-line is ignored (RFC 9112 §2.2): the same head, two octets on. | `Rfc9112.parseRequestHead_emptyLine_wire` | `Rfc9112.lean` |
| Every octet of an accepted request-target is `VCHAR`: no obs-text, no control, no SP. | `Rfc9112.parseRequestHead_target_vchar` | `Rfc9112.lean` |

Only Lean's three standard axioms; `native_decide` 0.

## Interface

The readers' bodies are not exported: `parseRequestHead`, `parseResponseHead`,
`framing`, `decodeChunked` and the parsers they are built from are reached
through what they are proved to read — `parseRequestHead_wire`,
`parseRequestHead_framing_error`, `parseRequestHead_emptyLine_wire`,
`parseRequestHead_connect_content`, `parseResponseHeadAt_wire`,
`parseResponseHead_folded`, `requestLine_runs`, `headerLine_runs`,
`headerBlock_runs`, `statusLine_runs`, `chunkHeader_runs`, `chunkedAux_data`,
`chunkedAux_last`, `trailerSection_of_headerBlock`, `framing_one_contentLength`,
`framing_none_of_absent`, `Unfold.unfoldObsFold_data` — and through the
refusals the module notes list. What is exported is what a client states things
in: the grammar's octets and octet classes, the numerals and their values, the
resource caps, the field names' spelling, the wire spelling of requests, status
lines, chunked bodies and folded heads, and the Prop specifications. Each such
definition says why in its docstring. A closed run of a reader on a literal
input needs its body, so the package's vectors of that kind are in the plain
file `Rfc9112/KernelChecked.lean`.

## The honest wall

* **The `Feeder`'s append law** (`feedAll_append`) is false as equality of
  `Feeder` values; the non-terminal case is true and unproved. The general law
  is a decidable proposition (`ChunkingAgrees`) checked at every split point of
  representative messages.
* **The `Feeder`'s chunked-body phase is O(n²)** in the number of feeds.
* **`hexToNat` is not proved the inverse of any rendering**; it is applied only
  to validated `1*HEXDIG`, with a lower bound by significant digits.
* **What is refused on purpose:** obs-fold in a trailer section and in a
  request; a CONNECT request carrying content; a second empty line before
  the request-line; a `Transfer-Encoding` list with empty elements
  (`,chunked`, against RFC 9110 §5.6.1.2 — declared, pending a decision). A request-target is checked to be `VCHAR` only, not validated
  as a URI; `Host` is not validated;
  `Connection` is not interpreted. The rule that a response to `HEAD`, or a
  1xx, 204 or 304, has no content lives in the HTTP client that uses this
  parser.
* **Whose reader.** In the Formality stack `parseResponseHead` is the HTTP
  client's reader. Servers read requests with Lean's `Std.Http`, whose loop is
  `partial`, so the server-side rows are trusted to it, not proved.

## Standards

| Document | What this package implements |
|---|---|
| [RFC 9112](https://www.rfc-editor.org/rfc/rfc9112) — HTTP/1.1 | Message framing (§6), chunked coding and trailers (§7), head syntax (§2–§5) for responses and requests, obs-fold (§5.2), request rendering. |

Split out of formality-parse on 2026-11-14; the namespace is `Rfc9112`.
`lake exe rfc9112test` runs the behavioural suite (smuggling shapes, chunk
extensions, rejection positions); `tool/mutations.sh` the mutation tests
(H1–H12, S3, S4, M1–M8).

## Depending on it

`formality-rfc9112` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-rfc9112"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-rfc9112"
```

or in a `lakefile.lean`:

```lean
require «formality-rfc9112» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-rfc9112"
```

It requires `formality-core`, `formality-parse`, `formality-rfc9110`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
