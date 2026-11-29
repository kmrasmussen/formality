# formality-rfc4648

RFC 4648 — base64, base64url, base32, base32hex and base16 — as one encoder
and one strict, canonical decoder, with the specification proved about them.
It exists so that every call site names its encoding: unpadded base64url sent
where an HTTP Basic header needs §4 base64 is a real defect, and the first
rung of the standards ladder that every encoding user above it sits on.

## What it is

RFC 4648, *The Base16, Base32, and Base64 Data Encodings*, in full: base64
(§4), base64url (§5), base32 (§6), base32hex (§7) and base16 (§8), as **one**
encoder and **one** strict decoder, with the specification proved about them.
Every call site names its encoding (`.base64`, `.base64url`,
`.base64urlUnpadded`, `.base32`, `.base32hex`, `.base16`, `.base16Lower`);
the word "base64" alone resolves to nothing, because confusing two of them
(unpadded base64url sent where an HTTP Basic header needs §4 base64) is a
real defect this package was written to end.

The library imports nothing but Lean core. The test suite additionally uses
formality-core's harness and `Formality.Spec`.

```lean
inductive Encoding | base64 | base64url | base64urlUnpadded | base32 | base32hex | base16 | base16Lower
def encodeString (e : Encoding) (bs : ByteArray) : String
def decode (e : Encoding) (s : String) : Option ByteArray          -- strict
structure Text (e : Encoding) where toString : String; bytes : ByteArray; spec : encodeString e bytes = toString
def encode (e : Encoding) (bs : ByteArray) : Text e
def Text.parse? (e : Encoding) (s : String) : Option (Text e)
```

`Text e` carries its encoding in its type, so `Text .base64` and
`Text .base64url` cannot be confused, and its `spec` field makes an
inconsistent `Text` unconstructible. `base64urlUnpadded` is §3.2's exception
("unless the specification referring to this document explicitly states
otherwise") as an encoding of its own, for specifications that waive padding
(JOSE, RFC 7515 §2). `base16Lower` is §8's case-insensitive base16 in the
lower-case spelling git, sha256sum and AWS SigV4 use; each case has its own
strict decoder.

The proofs are stated once, over `Rfc4648.Scheme` (an alphabet, a quantum and
whether the final quantum is padded), and every `Encoding` maps to a scheme.

## Guarantees

| Guarantee | Theorem / Spec | File |
|---|---|---|
| Every byte string decodes from its encoding (round trip) | `Rfc4648.Scheme.decode_encode` | `Rfc4648/Codec.lean` |
| A string that decodes is *the* encoding of what it decodes to (canonicality, §3.5) | `Rfc4648.Scheme.encode_decode` | `Rfc4648/Codec.lean` |
| No two spellings decode to the same bytes | `Rfc4648.Scheme.decode_injective` | `Rfc4648/Codec.lean` |
| The bits the characters carry are the input's bits, most significant first, then zero pad bits (§4/§6/§8 grouping, §3.5) | `Rfc4648.Scheme.encode_bits` | `Rfc4648/Codec.lean` |
| Padded output is the unpadded output plus exactly the `=` completing the final quantum, in whole quanta; unpadded output is ⌈8m/k⌉ characters (§3.2) | `Rfc4648.Scheme.encode_padded`, `Rfc4648.Scheme.length_padded`, `Rfc4648.Scheme.length_unpadded` | `Rfc4648/Codec.lean` |
| Every output character is in the table or is `=`; never LF or CR (§3.1) | `Rfc4648.Scheme.mem_encode`, `Rfc4648.Scheme.encode_no_line_feed` | `Rfc4648/Codec.lean` |
| A non-alphabet character is refused (§3.3) | `Rfc4648.Scheme.decode_rejects_nonAlphabet` | `Rfc4648/Codec.lean` |
| `=` only at the end, exactly as many as the final quantum needs (§3.3's two MAYs, declined) | `Rfc4648.Scheme.decode_shape` | `Rfc4648/Codec.lean` |
| §5 and §7 are the previous scheme with another table, as the RFC says | `Rfc4648.base64url_scheme`, `Rfc4648.base32hex_scheme`, `Rfc4648.Alphabet.base64url_differs_at_62_63` | `Rfc4648/Encoding.lean`, `Rfc4648/Alphabet.lean` |
| Round trip and canonicality at the `String`/`ByteArray` entry points | `Rfc4648.decode_encodeString`, `Rfc4648.encodeString_of_decode`, `Rfc4648.decode_injective` | `Rfc4648/Encoding.lean` |
| A decoded string contains no character outside its encoding (so `.` is a safe delimiter beside unpadded base64url) | `Rfc4648.not_mem_of_decode`, `Rfc4648.base64urlUnpadded_no_dot` | `Rfc4648/Encoding.lean` |
| "Six bits per character" is literally six bits of the input: s base-`b^k` digits are the `k·s` base-b digits | `Rfc4648.Digits.flatMap_expand_pow` | `Rfc4648/Digits.lean` |
| §10's 28 test vectors, each the kernel evaluating the encoder (no `native_decide`) | `Rfc4648.Vectors.base64_foobar`, `Rfc4648.Vectors.base32_foobar`, `Rfc4648.Vectors.base32hex_foobar`, `Rfc4648.Vectors.base16_foobar` and the 24 shorter ones | `Rfc4648/Vectors.lean` |
| The strictness property rejects a decoder that tolerates line breaks (counter-implementation rejected on `"Zg==\n"`) | `Rfc4648Test.strictSpec` | `test/Rfc4648Test.lean` |
| "Encodes as §4 base64" rejects unpadded base64url (rejected on the bytes `0xfb 0xff`) | `Rfc4648Test.basicSpec` | `test/Rfc4648Test.lean` |

The two `Formality.Spec`s live in the test suite because the library imports
nothing outside Lean core. Each alphabet table being a bijection onto
printable US-ASCII without `=` is one boolean the kernel decides per table
(`decide +kernel`); a table that broke it would not elaborate.

## What is exposed, and why

Every module is a Lean `module`, and a body is `@[expose]`d only when it IS
the specification a client is entitled to compute with — never because some
client happened to evaluate it. Exposure means interface.

* **Exposed: the RFC's data.** The pad character, the alphabet tables
  (`Alphabet.base64` … `base16Lower`, `tableEnc`/`Alphabet.enc`), the schemes
  (`Scheme.base64`, `base32`, `base16`, `Encoding.scheme`) and §3.2's
  exception (`Scheme.unpadded`). They are the RFC's normative content, not an
  implementation of it, so dependents may decide facts over them.
* **Hidden: the codec.** The encoder, the decoder and their workers are
  reached through their theorems. A client that needs an encoding of closed
  data inside an exported proof cites the RFC's procedure, stated as
  theorems: `Scheme.encode_quantum`, `Scheme.chunk_bits6`,
  `Scheme.encode_bits6_cons3`, `Scheme.encode_bits6_one` and
  `Scheme.encode_bits6_two` (§4's 24-bit group, in the form
  `simp only` applies down a closed list), `encodeString_eq_ofList`,
  `encodeString_empty`, `decode_empty`. A leaf example that consumes nothing
  can instead live in a non-`module` file, which sees every body.
* **Inside the package**, a module that reasons about or evaluates a
  sibling's hidden body uses `import all` of it (`Codec`, `Encoding`,
  `Vectors`, the suite): a package's own proofs see its own implementation.

A public theorem proved by the term `rfl` would be exported as a `@[defeq]`
lemma, which Lean refuses over a hidden body; such laws are proved by `(rfl)`
instead, so they stay theorems rather than unfolding rules.

## Axioms

`#print axioms`, run on the exported tree of the first release (Lean v4.35.0) from a plain file importing Rfc4648:

```
'Rfc4648.Scheme.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rfc4648.Scheme.encode_decode' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rfc4648.Scheme.encode_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rfc4648.decode_encodeString' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rfc4648.encodeString_of_decode' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rfc4648.Vectors.base64_foobar' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`propext`, `Classical.choice` and `Quot.sound` are Lean's three standard axioms; nothing here rests on `sorryAx`, on an axiom `native_decide` adds (Lean 4.35 adds one per use, named `<theorem>._native.native_decide.ax_…`) or on an axiom of the package's own.

**Trust surface.** The project's audit, over the `Rfc4648` library and the
`Rfc4648.` namespace, measured a trust surface of **0** — *"no extern, no
opaque, no axiom"* — and set the floors at 440 audited declarations and 191
theorems (first measurement, 2026-10-23). The proofs use no `sorry` and no
`native_decide`; the package's own account records their axioms as
`propext`, `Classical.choice` and `Quot.sound`.

## The honest wall

* **The compiler is not the kernel.** The theorems are about the definitions;
  the compiled code is trusted to implement them, as everywhere in Lean. The
  test suite runs the §10 vectors, the strictness cases and the round trips
  through the compiled entry points to cover that gap by testing, not proof.
* **Speed.** The codec is `List UInt8` recursion with `Nat` arithmetic per
  quantum, linear but slower than an imperative loop: measured on 2026-10-23,
  1 MB encodes in about 0.35 s and decodes in about 0.33 s, 10 MB in about
  4 s. That is ample for tokens, JWTs and `data:` URLs of images, not for
  bulk data. The intended fix, not done, is a `ByteArray` loop proved equal to
  `Scheme.encode` and installed with `@[csimp]`, so the proofs keep speaking
  about what runs.
* **Strict by design, which is a refusal of permitted input.** The decoder
  accepts exactly the image of the encoder: no whitespace or line breaks, no
  other table's characters, no missing, excess or interior padding, no
  non-zero pad bits, no other case. RFC 4648 allows a decoder several of these
  leniencies (§3.3's MAYs); every one is declined, because each gives a byte
  string a second spelling, and a second spelling at a trust boundary (a MAC
  tag, a credential, a digest) is a collision. Input from a producer that
  wraps lines (MIME) or omits padding where the referring specification does
  not waive it is refused.
* **No case-insensitive base16 decoder.** §8 calls base16 case-insensitive.
  `base16` and `base16Lower` each decode only their own case, because a
  decoder that accepts both is non-canonical by construction.
* **The mutation evidence is by hand.** The §10 vectors were checked to fail
  on a changed output when they were written; this package has no repeatable
  mutation table of its own.

## Standards

* [RFC 4648](https://www.rfc-editor.org/rfc/rfc4648), *The Base16, Base32,
  and Base64 Data Encodings*: §3.1–§3.5 (the implementation requirements),
  §4 base64, §5 base64url, §6 base32, §7 base32hex, §8 base16, §10 test
  vectors.

Coverage, clause by clause (2026-11-09): every one of the RFC's 16 clauses
(4 correctness requirements, 3 options, 5 encoding definitions, 4 groups of
test vectors) is **PROVED** by a theorem or definition of the library itself,
never of the test suite, and so are all 49 finer requirements they cover;
none is missing, partial or not provable.

## Building and testing

```
lake build
lake exe rfc4648test
```

`lake build` builds the library and the suite (both are default targets) and
checks every theorem, including the 28 kernel-evaluated vectors.

`lake exe rfc4648test` runs, as compiled code: the §10 vectors through `encode` and
`decode` for every encoding; the strictness cases (line breaks, other tables'
characters, missing, excess and interior padding, non-zero pad bits, the
other case); round trips of all 256 byte values and of every length from 0 to
39; a 1 MB round trip with its exact encoded length; and the base16 spellings.
It needs nothing beyond the toolchain.

## Depending on it

`formality-rfc4648` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.5.0`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-rfc4648"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.5.0"
subDir = "formality-rfc4648"
```

or in a `lakefile.lean`:

```lean
require «formality-rfc4648» from git "https://github.com/kmrasmussen/formality" @ "v0.5.0" / "formality-rfc4648"
```

It requires `formality-core`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
