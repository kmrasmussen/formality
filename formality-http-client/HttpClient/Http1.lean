-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
  HttpClient.Http1 -- HTTP/1.1 framing with no connection in it. Began as the
  smallest framing needed to demo the TLS binding, as formality-tls's
  `HttpCore`; moved here, above the transport, in November 2026.

  The chunked-decoding approach is adapted, unchanged, from the TCP demo this
  work began with. That file's comment is worth repeating: servers send
  `Transfer-Encoding: chunked` even when you ask for `Connection: close`, and a
  client that ignores chunking silently returns bodies with hex size markers
  embedded in them. It looks like it works until it doesn't.

  Requests are rendered by ONE builder, `Request.render`, over validated
  types — see "Requests: one builder" below.

  This is the half of `Http` with no connection in it: the
  response reader, the request builder, `Host`, `User-Agent`, `session` over
  any wire, and the specs that pin them. `Http` imports it and adds what
  sends — `exchangeOn`, `exchange`, `requestVia` and the verbs over a
  `Tls.Transport` — so every name is where it was, and a module that only
  builds or reads HTTP (formality-http-client's request policy, a Worker's
  `fetch`) links neither OpenSSL nor a socket.
-/
public import Rfc9112.Request
public import Rfc9112.Response
public import Rfc9112.Chunked
public meta import Rfc9112.Request -- shake: keep (the `#guard`s below run `Field.value?` and `RequestTarget.ofString?`)
import KernelDecide
meta import KernelDecide
public import Tls.TransportCore
public meta import Tls.TransportCore -- shake: keep (the `#guard`s evaluate `Transport.plaintext`/`.tls`)
public import Spec.Yields
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Lemmas
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString

public section
@[expose] section

namespace Http

/-- A response, as text. **No reason phrase**: RFC 9112 §4 — "A client
SHOULD ignore the reason-phrase content because it is not a reliable channel
for information". Until 2026-11-07 it was a field, read only by demo
printers; now no code can branch on it, because there is nothing to read, and
a phrase that is not UTF-8 no longer fails a response. -/
structure Response where
  status  : Nat
  headers : Array (String × String)
  body    : String
deriving Repr, Inhabited

def Response.header? (r : Response) (name : String) : Option String :=
  let wanted := name.toLower
  (r.headers.find? fun (k, _) => k.toLower == wanted).map (fun kv => kv.2)

/-- Why a request was refused **before a byte was sent**. Each names the
input that could not become part of a request head; none echoes a header
*value*, since a refused `Authorization` value is still a credential. Strings
are shown `quote`d, so a refused CR or LF cannot reach a log line raw. -/
inductive Refusal where
  /-- Not a request-target: empty, or a character outside `VCHAR`. -/
  | target (target : String)
  /-- Not one of RFC 9110's methods. -/
  | method (method : String)
  /-- Not a field-name `token`. -/
  | headerName (name : String)
  /-- The value of this (valid) field is not `field-content`, or is padded. -/
  | headerValue (name : String)
  /-- A field the builder owns and computes itself (`reservedNames`). -/
  | reserved (name : String)
  /-- The `Host` value is not a valid field value. -/
  | authority (authority : String)
  /-- More fields or a larger body than the RFC 9112 parser accepts. -/
  | limits (e : Rfc9112.RequestError)
  /-- Content for a method that anticipates none (`GET`, `HEAD`, `DELETE`, …;
  RFC 9110 §9.3.1, §9.3.2, §9.3.5): `Request.contentAllowed`. -/
  | content (method : Rfc9110.Method)
  /-- Not a `User-Agent` this client sends: the product is not a `token`, or
  the version is not numerals separated by dots (`UserAgent`). -/
  | userAgent (product version : String)
  /-- An `Authorization` field beside a bearer token (`Http.BearerRequest`):
  RFC 6750 §2, "Clients MUST NOT use more than one method to transmit the
  token in each request"; and RFC 9110 §11.6.2's `Authorization = credentials`
  holds one. -/
  | credential
  /-- RFC 9110 §5.3: a field named twice in the caller's headers (names are
  case-insensitive, so `Accept` and `accept` are one name). The client sends
  each name at most once (`Request.render_names_distinct`). -/
  | repeated (name : String)
deriving Repr

def Refusal.toString : Refusal → String
  | .target t => s!"not a request-target: {t.quote}"
  | .method m => s!"not an HTTP method: {m.quote}"
  | .headerName n => s!"not a header field name: {n.quote}"
  | .headerValue n => s!"the value of header {n.quote} is not a valid field value"
  | .reserved n => s!"header {n.quote} is computed by the request builder and cannot be supplied"
  | .authority a => s!"not a valid Host value: {a.quote}"
  | .limits e => s!"{e}"
  | .content m => s!"a {m.render} request carries no content (RFC 9110 §9.3)"
  | .userAgent p v => s!"not a User-Agent product: {p.quote}/{v.quote}"
  | .credential => "an Authorization field beside the bearer token (RFC 6750 §2: one method per request)"
  | .repeated n => s!"header {n.quote} is named more than once; send one field, its values joined by commas \
      if its definition is a list (RFC 9110 §5.3)"

instance : ToString Refusal := ⟨Refusal.toString⟩

inductive HttpError where
  | tls    (e : Tls.TlsError)
  | decode (message : String)
  /-- The request was not sent: an input could not be rendered safely. -/
  | refused (r : Refusal)
deriving Repr

def HttpError.toString : HttpError -> String
  | .tls e    => s!"transport: {e}"
  | .decode m => s!"decode error: {m}"
  | .refused r => s!"request refused before sending: {r}"

instance : ToString HttpError where
  toString := HttpError.toString

/-- A response whose body is BYTES. What `parseResponse` produces before it
insists the body is UTF-8 — an S3 object, an image, is not text, and decoding
it would turn every JPEG into a `decode error`. -/
structure RawResponse where
  status  : Nat
  headers : Array (String × String)
  body    : ByteArray

def RawResponse.header? (r : RawResponse) (name : String) : Option String :=
  let wanted := name.toLower
  (r.headers.find? fun (k, _) => k.toLower == wanted).map (fun kv => kv.2)

/-! ## Responses: framing knows the request (RFC 9110 §6, RFC 9112 §6.3)

Until 2026-11-07 `parseResponseBytes` took the bytes alone: the first
status-line was taken as final, and the body was framed by the header fields
alone. RFC 9110 §6 makes a client "retain knowledge of the request when
parsing" a response, and two of RFC 9112 §6.3's rules cannot be applied
without it:

* a response to `HEAD`, and every `1xx`, `204` and `304`, has no content —
  whatever `Content-Length` or `Transfer-Encoding` it carries, which "a client
  MUST ignore" (§6.3 rule 1). A `HEAD` answered `Content-Length: 1234` was read
  as a truncated body and reported as a decode error;
* interim `1xx` responses precede the final one, and "a client MUST be able to
  parse one or more 1xx responses received prior to a final response, even if
  the client does not expect one" (RFC 9110 §15.2). A `100 Continue` or `103
  Early Hints` was returned to the caller as the answer.

`responseFraming` is the decision, `frameBody` applies it, `finalHead` skips
the interim responses; the theorems below are about those functions, which
`parseResponseBytes` is made of. -/

/-- How a response's content is delimited (RFC 9112 §6.3). -/
inductive ResponseFraming where
  /-- No content, whatever the header fields say (rules 1 and 2). -/
  | bodiless
  /-- Exactly `n` octets (rule 6). -/
  | length (n : Nat)
  /-- The chunked transfer coding (rule 4). -/
  | chunked
  /-- Neither field: the content runs to the end of the connection (rule 8). -/
  | untilClose
deriving DecidableEq, Repr

/-- Whether a status code is informational (`1xx`). -/
def isInterim (status : Nat) : Bool := 100 ≤ status && status < 200

/-- **The framing decision**, from the request's method, the response's status
and the framing its header fields imply (`Rfc9112.framing`, which has
already refused `Content-Length` beside `Transfer-Encoding` and every other
smuggling shape). -/
def responseFraming (method : Rfc9110.Method) (status : Nat)
    (fields : Rfc9112.BodyFraming) : ResponseFraming :=
  if method = .head || isInterim status || status == 204 || status == 304 then .bodiless
  else if method = .connect && 200 ≤ status && status < 300 then .bodiless
  else match fields with
    | .none => .untilClose
    | .contentLength n => .length n
    | .chunked => .chunked

/-- **RFC 9112 §6.3 rule 1 / RFC 9110 §9.3.2: a response to `HEAD` has no
content**, and its `Content-Length` and `Transfer-Encoding` are ignored. -/
theorem responseFraming_head (status : Nat) (f : Rfc9112.BodyFraming) :
    responseFraming .head status f = .bodiless := by
  simp [responseFraming]

/-- **`1xx`, `204` and `304` have no content** (RFC 9112 §6.3 rule 1), whatever
the header fields say — and whatever the method. -/
theorem responseFraming_noContent (m : Rfc9110.Method) (status : Nat)
    (f : Rfc9112.BodyFraming)
    (h : isInterim status = true ∨ status = 204 ∨ status = 304) :
    responseFraming m status f = .bodiless := by
  unfold responseFraming
  rcases h with h | h | h <;> simp [h]

/-- **Otherwise the header fields decide**, one way each (rules 4, 6, 8). -/
theorem responseFraming_fields (m : Rfc9110.Method) (status : Nat)
    (f : Rfc9112.BodyFraming) (hm : m ≠ .head) (hc : m ≠ .connect)
    (hs : isInterim status = false) (h204 : status ≠ 204) (h304 : status ≠ 304) :
    responseFraming m status f =
      match f with
      | .none => .untilClose
      | .contentLength n => .length n
      | .chunked => .chunked := by
  simp [responseFraming, hm, hc, hs, h204, h304]

/-- The content, framed. -/
def frameBody (f : ResponseFraming) (rawBody : ByteArray) : Except HttpError ByteArray :=
  match f with
  | .bodiless => .ok .empty
  | .chunked =>
      -- The proved decoder: `1*HEXDIG` sizes, leading zeros included (`010`
      -- is 16; `0x10` and `+10` are refused rather than silently read as 16),
      -- the last chunk any run of `0`s, truncation reported as truncation,
      -- and trailer fields parsed and checked rather than ignored.
      match Rfc9112.decodeChunked rawBody with
      | .error e => .error (.decode s!"chunked body: {toString e}")
      | .ok cb => .ok cb.data
  | .length n =>
      -- Honour the declared length. A short body is a truncated response,
      -- not a shorter one: accepting it is how a truncated JSON document
      -- becomes a successfully-parsed smaller document.
      if rawBody.size < n then
        .error (.decode s!"body shorter than Content-Length: {rawBody.size} < {n}")
      else .ok (rawBody.extract 0 n)
  | .untilClose => .ok rawBody

/-- **RFC 9112 §6.3 ¶ (rule 6, "incomplete"), §8: a length-delimited body is
never shorter than its `Content-Length`.** If the connection closed before `n`
octets arrived, the result is an error — the message is recorded as incomplete
— never a shorter body. -/
theorem frameBody_length (n : Nat) (raw b : ByteArray) (h : frameBody (.length n) raw = .ok b) :
    b.size = n := by
  simp only [frameBody] at h
  split at h
  · cases h
  · cases h
    simp only [ByteArray.size_extract]
    omega

/-- **RFC 9112 §8: a chunked body is the decoder's complete decoding, or an
error.** A truncated or malformed chunked body (`decodeChunked` refuses both)
yields no body at all. -/
theorem frameBody_chunked (raw b : ByteArray) (h : frameBody .chunked raw = .ok b) :
    ∃ cb, Rfc9112.decodeChunked raw = .ok cb ∧ b = cb.data := by
  simp only [frameBody] at h
  split at h
  · cases h
  · rename_i cb hcb; cases h; exact ⟨cb, hcb, rfl⟩

/-- A bodiless response's content is empty, whatever followed its head. -/
theorem frameBody_bodiless (raw : ByteArray) : frameBody .bodiless raw = .ok .empty := rfl

/-- **The final response's head, after any interim `1xx` ones** (RFC 9110
§15.2). Each interim head is parsed with the same proved parser and skipped; a
`101 Switching Protocols` is refused, since this client never asks to upgrade
(`upgrade` is a reserved field, `reservedNames`). `fuel` bounds the number of
heads; `parseResponseBytes` passes the input's size, which no input can
exhaust, since every head is at least one octet. -/
def finalHead : Nat → ByteArray → Except HttpError (Rfc9112.ResponseHead × ByteArray)
  | 0, _ => .error (.decode "more interim (1xx) responses than octets")
  | fuel + 1, raw =>
    match Rfc9112.parseResponseHead raw with
    | .error e => .error (.decode s!"response head: {toString e}")
    | .ok head =>
      let rest := raw.extract head.bodyStart raw.size
      if head.line.status == 101 then .error (.decode "101 Switching Protocols, but no upgrade was requested")
      else if isInterim head.line.status then finalHead fuel rest
      else .ok (head, rest)

/-- **The head `finalHead` returns is a final response**: never `1xx`. -/
theorem finalHead_final (fuel : Nat) (raw : ByteArray) (head : Rfc9112.ResponseHead)
    (rest : ByteArray) (h : finalHead fuel raw = .ok (head, rest)) :
    isInterim head.line.status = false := by
  induction fuel generalizing raw with
  | zero => simp [finalHead] at h
  | succ k ih =>
    unfold finalHead at h
    split at h
    · cases h
    · rename_i hd _
      simp only at h
      split at h
      · cases h
      · split at h
        · exact ih _ h
        · rename_i hi; cases h; simpa using hi

/-- **The head `finalHead` returns was parsed by the proved parser**, from a
suffix of the input, and its framing is that parser's single framing. -/
theorem finalHead_parsed (fuel : Nat) (raw : ByteArray) (head : Rfc9112.ResponseHead)
    (rest : ByteArray) (h : finalHead fuel raw = .ok (head, rest)) :
    ∃ suffix, Rfc9112.parseResponseHead suffix = .ok head ∧
      rest = suffix.extract head.bodyStart suffix.size ∧
      Rfc9112.framing head.headers = .ok head.body := by
  induction fuel generalizing raw with
  | zero => simp [finalHead] at h
  | succ k ih =>
    unfold finalHead at h
    split at h
    · cases h
    · rename_i hd hp
      simp only at h
      split at h
      · cases h
      · split at h
        · exact ih _ h
        · cases h
          exact ⟨raw, hp, rfl, Rfc9112.responseHead_framing_unique hp⟩

/-- A response's header fields, from its head alone. Header names arrive
already lowercased and OWS-stripped by `headerLine`; decoded here for this
package's String-keyed interface. -/
def headFields (head : Rfc9112.ResponseHead) : Array (String × String) :=
  head.headers.foldl (init := #[]) fun acc h =>
    match String.fromUTF8? h.name, String.fromUTF8? h.value with
    | some n, some v => acc.push (n, v)
    | _, _ => acc

/-- Parse a whole raw response to a request with method `method`, keeping the
body as bytes: interim `1xx` heads skipped (`finalHead`), the content framed by
`responseFraming` from the method, the status and the header framing, and cut
by `frameBody`. See `parseResponse` for why the head goes through
`formality-parse`'s proved RFC 9112 parser. -/
def parseResponseBytes (method : Rfc9110.Method) (raw : ByteArray) :
    Except HttpError RawResponse :=
  match finalHead (raw.size + 1) raw with
  | .error e => .error e
  | .ok (head, rawBody) =>
    match frameBody (responseFraming method head.line.status head.body) rawBody with
    | .error e => .error e
    | .ok bodyBytes =>
        .ok { status := head.line.status, headers := headFields head, body := bodyBytes }

/-- **What `parseResponseBytes` returns is the final response, framed as
RFC 9112 §6.3 says**: its status is not `1xx`, and its body is `frameBody` of
`responseFraming` — so for a `HEAD`, a `204` or a `304` it is empty, and for a
`Content-Length` it is exactly that long. -/
theorem parseResponseBytes_framed (method : Rfc9110.Method) (raw : ByteArray)
    (r : RawResponse) (h : parseResponseBytes method raw = .ok r) :
    ∃ head rawBody, finalHead (raw.size + 1) raw = .ok (head, rawBody) ∧
      r.status = head.line.status ∧ isInterim r.status = false ∧
      frameBody (responseFraming method head.line.status head.body) rawBody = .ok r.body := by
  unfold parseResponseBytes at h
  split at h
  · cases h
  · rename_i head rawBody hf
    split at h
    · cases h
    · rename_i body hb
      cases h
      exact ⟨head, rawBody, hf, rfl, finalHead_final _ _ _ _ hf, hb⟩

/-- **No trailer field is merged into the header section** (RFC 9110
§6.5.1, RFC 9112 §7.1.2: "A recipient MUST NOT merge a received trailer field
into the header section unless …"): the fields a response is returned with
are `headFields` of its final head — a function of the head alone, so nothing
after it (a chunked body's trailer section in particular) can reach them. The
trailers are decoded apart (`Rfc9112.ChunkedBody`) and dropped with the
chunk framing (`frameBody_chunked`). -/
theorem parseResponseBytes_headers (method : Rfc9110.Method) (raw : ByteArray)
    (r : RawResponse) (h : parseResponseBytes method raw = .ok r) :
    ∃ head rawBody, finalHead (raw.size + 1) raw = .ok (head, rawBody) ∧
      r.headers = headFields head := by
  unfold parseResponseBytes at h
  split at h
  · cases h
  · rename_i head rawBody hf
    split at h
    · cases h
    · cases h
      exact ⟨head, rawBody, hf, rfl⟩

/-- A response to `HEAD` has an empty body, whatever its header fields say. -/
theorem parseResponseBytes_head (raw : ByteArray) (r : RawResponse)
    (h : parseResponseBytes .head raw = .ok r) : r.body = .empty := by
  obtain ⟨head, rawBody, _, _, _, hb⟩ := parseResponseBytes_framed _ raw r h
  rw [responseFraming_head, frameBody_bodiless] at hb
  exact (Except.ok.inj hb).symm

/-! ## The client parses and decodes chunked (RFC 9112 §6.1, §7.1), stated of its output

> "A recipient MUST be able to parse the chunked transfer coding" (§6.1);
> "A recipient MUST be able to parse and decode the chunked transfer coding"
> (§7.1).

`frameBody_chunked` is the soundness half, and about a helper: *if* the client
returns a chunked body, it is the decoder's output. The rows ask the other
half, of the client: that it **can** read one. `parseResponseBytes_chunked`
states it of `parseResponseBytes` itself, from the octets up — every response
whose head is of the grammar's shape (`Rfc9112.parseResponseHead_wire`),
framed `chunked`, answering a request whose answer may carry content, whose
body is a chunked body of well-formed chunks (any well-formed extensions on
any chunk, the last included) and any trailer section the decoder reads
(`Rfc9112.Chunked.TrailerReads`: the empty one, and every permitted
section, `Rfc9112.Trailers.trailerReads_fields`), is read as its status
and **the concatenation of the chunks' data** — nothing of the chunk framing,
the extensions or the trailers in it.

"Well-formed chunk" is the grammar's (`Rfc9112.Chunked.DataChunk.WF`):
`chunk-size = 1*HEXDIG`, leading zeros included, and the last chunk is any run
of `0`s (`last-chunk = 1*("0")`, `Rfc9112.Chunked.ZeroRun`). Until
2026-11-11 the decoder took canonical hex only, so a legal `05` and a last
chunk `000` were refused and these rows were MISSING; formality-parse's
`Rfc9112.Chunked.sizesSpec` pins the change, with the old decoder as its
counter.

`chunkedSpec` exhibits the client this property exists to refuse: one that
frames a chunked response as read-to-close and hands its caller the chunk-size
lines with the data — the defect this file's header comment was written
about. -/

/-- A response framed `chunked` answers a request whose answer can carry
content, so it is not interim. -/
theorem isInterim_of_chunked {m : Rfc9110.Method} {s : Nat}
    (h : responseFraming m s .chunked = .chunked) : isInterim s = false := by
  cases hi : isInterim s
  · rfl
  · rw [responseFraming_noContent m s .chunked (.inl hi)] at h; cases h

/-- **`finalHead` reads a final head of the grammar's shape and hands back
exactly the octets after it**, whatever they are. -/
theorem finalHead_wire {d1 d2 d3 : UInt8} (h1 : Rfc9112.isDigit d1 = true)
    (h2 : Rfc9112.isDigit d2 = true) (h3 : Rfc9112.isDigit d3 = true)
    (reason : ByteArray) (hr : ∀ b ∈ reason.data.toList, Rfc9112.isReasonByte b = true)
    (fs : List (ByteArray × ByteArray))
    (hfs : ∀ f ∈ fs, Rfc9112.NameTok f.1 ∧ Rfc9112.ValueOk f.2)
    (hlen : fs.length ≤ Rfc9112.maxHeaders) (f : Rfc9112.BodyFraming)
    (hf : Rfc9112.framing (fs.map Rfc9112.toHeaderL).toArray = .ok f)
    (hi : isInterim (Rfc9112.statusOf d1 d2 d3) = false) (body : ByteArray) (fuel : Nat) :
    ∃ head, finalHead (fuel + 1) (Rfc9112.statusLineBytes d1 d2 d3 reason ++
        (Rfc9112.fieldsBytes fs ++ Rfc9112.crlfB) ++ body) = .ok (head, body) ∧
      head.line.status = Rfc9112.statusOf d1 d2 d3 ∧ head.body = f := by
  have h101 : (Rfc9112.statusOf d1 d2 d3 == 101) = false := by
    cases h : (Rfc9112.statusOf d1 d2 d3 == 101)
    · rfl
    · rw [beq_iff_eq.mp h] at hi; cases hi
  rw [finalHead, Rfc9112.parseResponseHead_wire h1 h2 h3 reason hr fs hfs hlen f hf body]
  simp only [h101, hi, Bool.false_eq_true, ite_false]
  rw [ByteArray.extract_append_eq_right (ByteArray.size_append ..).symm ByteArray.size_append]
  exact ⟨_, rfl, rfl, rfl⟩

/-- **rfc9112-6.1-1, 7.1-2 (and 7.1-1, 7.1.1-1) for the client: it reads every
chunked response of the grammar as its status and the concatenation of the
chunks' data.** `1*HEXDIG` sizes, leading zeros included; a last chunk of any
run of `0`s; any well-formed extensions on any chunk; any trailer section the
decoder reads; within the decoder's caps (`maxChunks`, `maxBodySize`).
Of `parseResponseBytes`, the one response reader. The conditions on the
request and the status are the RFC's (§6.3 rules 1–2: not `HEAD`, not `1xx`,
`204` or `304`, not a `2xx` to `CONNECT`, which this client never sends),
not this module's `responseFraming`: stated through `responseFraming`, the
theorem would hold vacuously of a client whose framing decision never says
`chunked`. -/
theorem parseResponseBytes_chunked {method : Rfc9110.Method} {d1 d2 d3 : UInt8}
    (h1 : Rfc9112.isDigit d1 = true) (h2 : Rfc9112.isDigit d2 = true)
    (h3 : Rfc9112.isDigit d3 = true)
    (reason : ByteArray) (hr : ∀ b ∈ reason.data.toList, Rfc9112.isReasonByte b = true)
    (fs : List (ByteArray × ByteArray))
    (hfs : ∀ f ∈ fs, Rfc9112.NameTok f.1 ∧ Rfc9112.ValueOk f.2)
    (hlen : fs.length ≤ Rfc9112.maxHeaders)
    (hf : Rfc9112.framing (fs.map Rfc9112.toHeaderL).toArray = .ok .chunked)
    (hm : method ≠ .head) (hc : method ≠ .connect) (hs : 200 ≤ Rfc9112.statusOf d1 d2 d3)
    (h204 : Rfc9112.statusOf d1 d2 d3 ≠ 204) (h304 : Rfc9112.statusOf d1 d2 d3 ≠ 304)
    (chs : List Rfc9112.Chunked.DataChunk) {z : ByteArray} (hz : Rfc9112.Chunked.ZeroRun z)
    (last : List Rfc9112.Chunked.ChunkExt)
    {tr : ByteArray} {hs : Rfc9112.Headers} (htr : Rfc9112.Chunked.TrailerReads tr hs)
    (hwf : ∀ ch ∈ chs, ch.WF) (hlast : ∀ e ∈ last, e.WF)
    (hn : chs.length < Rfc9112.maxChunks)
    (hsz : (Rfc9112.Chunked.bodyData chs).size ≤ Rfc9112.maxBodySize) :
    (parseResponseBytes method (Rfc9112.statusLineBytes d1 d2 d3 reason ++
        (Rfc9112.fieldsBytes fs ++ Rfc9112.crlfB) ++
        Rfc9112.Chunked.bodyWireZ chs z last tr)).map (fun r => (r.status, r.body))
      = .ok (Rfc9112.statusOf d1 d2 d3, Rfc9112.Chunked.bodyData chs) := by
  have hi : isInterim (Rfc9112.statusOf d1 d2 d3) = false := by
    simp only [isInterim, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have hrf := responseFraming_fields method _ .chunked hm hc hi h204 h304
  obtain ⟨head, hfh, hst, hb⟩ := finalHead_wire h1 h2 h3 reason hr fs hfs hlen .chunked hf
    hi (Rfc9112.Chunked.bodyWireZ chs z last tr) _
  unfold parseResponseBytes
  rw [hfh]
  simp only []
  rw [hst, hb, hrf]
  simp only [frameBody, Rfc9112.Chunked.decodeChunked_wireZ chs hz last htr hwf hlast hn hsz]
  rfl

/-! ## obs-fold in a response: replaced with SP (RFC 9112 §5.2, row `5.2-4`)

> "A user agent that receives an obs-fold in a response message … MUST
> replace each received obs-fold with one or more SP octets prior to
> interpreting the field value."

The client does: `Rfc9112.parseResponseHead` replaces each obs-fold in
a response head with SP, one per octet (`Rfc9112.unfoldObsFold`), and
then reads the head with the unchanged parser; for every head of folded field
lines of the grammar, `Rfc9112.parseResponseHead_folded` states what it
reads. Until 2026-11-11 the whole response was refused (`HeadError.obsFold`)
— MISSING against the MUST, and fixed in formality-parse, the layer that owns
the head reader. The client's own output on one folded
response, through every layer between the octets and the caller, is pinned by
`parseResponseBytes_obsFold` in the plain `TlsKernelChecked.lean` (a module
cannot evaluate formality-parse's hidden bodies). -/

/-- A response reader, as a caller of this module sees one: the request's
method and the octets that came back, in; a response or an error, out. -/
abbrev ResponseReader := Rfc9110.Method → ByteArray → Except HttpError RawResponse

/-- **The reader decodes chunked**: `parseResponseBytes_chunked`'s statement,
over readers. -/
def DecodesChunked (R : ResponseReader) : Prop :=
  ∀ (method : Rfc9110.Method) (d1 d2 d3 : UInt8),
    Rfc9112.isDigit d1 = true → Rfc9112.isDigit d2 = true →
    Rfc9112.isDigit d3 = true →
    ∀ (reason : ByteArray), (∀ b ∈ reason.data.toList, Rfc9112.isReasonByte b = true) →
    ∀ (fs : List (ByteArray × ByteArray)),
    (∀ f ∈ fs, Rfc9112.NameTok f.1 ∧ Rfc9112.ValueOk f.2) →
    fs.length ≤ Rfc9112.maxHeaders →
    Rfc9112.framing (fs.map Rfc9112.toHeaderL).toArray = .ok .chunked →
    method ≠ .head → method ≠ .connect → 200 ≤ Rfc9112.statusOf d1 d2 d3 →
    Rfc9112.statusOf d1 d2 d3 ≠ 204 → Rfc9112.statusOf d1 d2 d3 ≠ 304 →
    ∀ (chs : List Rfc9112.Chunked.DataChunk) (z : ByteArray),
      Rfc9112.Chunked.ZeroRun z → ∀ (last : List Rfc9112.Chunked.ChunkExt)
      (tr : ByteArray) (hs : Rfc9112.Headers), Rfc9112.Chunked.TrailerReads tr hs →
    (∀ ch ∈ chs, ch.WF) → (∀ e ∈ last, e.WF) → chs.length < Rfc9112.maxChunks →
    (Rfc9112.Chunked.bodyData chs).size ≤ Rfc9112.maxBodySize →
    (R method (Rfc9112.statusLineBytes d1 d2 d3 reason ++
        (Rfc9112.fieldsBytes fs ++ Rfc9112.crlfB) ++
        Rfc9112.Chunked.bodyWireZ chs z last tr)).map (fun r => (r.status, r.body))
      = .ok (Rfc9112.statusOf d1 d2 d3, Rfc9112.Chunked.bodyData chs)

theorem parseResponseBytes_decodesChunked : DecodesChunked parseResponseBytes :=
  fun _ _ _ _ h1 h2 h3 reason hr fs hfs hlen hf hm hc hs h204 h304 chs _ hz last _ _ htr hwf hlast
      hn hsz =>
    parseResponseBytes_chunked h1 h2 h3 reason hr fs hfs hlen hf hm hc hs h204 h304 chs hz last htr
      hwf hlast hn hsz

/-- **The plausible wrong client**: it reads the head exactly as
`parseResponseBytes` does, but frames a chunked response as read-to-close —
the transfer coding left on the content. Its caller gets `5\r\nhello\r\n0…`
for `hello`: what this file's header comment says a client that ignores
chunking returns, and what an earlier transport in this stack did with every
chunked response it failed to recognise before 2026-11-07. -/
def undecodingReader : ResponseReader := fun method raw =>
  match finalHead (raw.size + 1) raw with
  | .error e => .error e
  | .ok (head, rawBody) =>
    let f := match responseFraming method head.line.status head.body with
      | .chunked => .untilClose
      | f => f
    match frameBody f rawBody with
    | .error e => .error e
    | .ok b => .ok { status := head.line.status, headers := headFields head, body := b }

namespace ChunkedCounter
open Rfc9112

/-- `Transfer-Encoding: chunked`, the one field of the counterexample. -/
def fields : List (ByteArray × ByteArray) := [("Transfer-Encoding".toUTF8, "chunked".toUTF8)]

theorem fields_ok : ∀ f ∈ fields, NameTok f.1 ∧ ValueOk f.2 := by
  unfold fields NameTok ValueOk; decide

theorem framing_chunked : framing (fields.map toHeaderL).toArray = .ok .chunked :=
  (framing_chunked_iff _ (by kernel_decide) (by kernel_decide)).2 (by kernel_decide)

/-- One chunk, `5` / `hello`, no extension. -/
def chunk : Chunked.DataChunk := { size := ⟨#[53]⟩, exts := [], data := ⟨#[104, 101, 108, 108, 111]⟩ }

theorem chunk_wf : chunk.WF := by
  refine ⟨by decide, ?_, by kernel_decide, by decide, by kernel_decide, by simp [chunk]⟩
  intro b hb
  simp only [chunk, List.mem_singleton] at hb
  subst hb
  decide

end ChunkedCounter

/-- **The spec.** `parseResponseBytes` decodes every well-formed chunked
response; `undecodingReader` does not — on `HTTP/1.1 200 OK`,
`Transfer-Encoding: chunked`, `5\r\nhello\r\n0\r\n\r\n` it returns all fifteen
octets, not the five of `hello`. -/
def chunkedSpec : Formality.Spec ResponseReader where
  prop := DecodesChunked
  impl := parseResponseBytes
  satisfies := parseResponseBytes_decodesChunked
  counter := undecodingReader
  rejects := by
    intro h
    have hd : Rfc9112.isDigit 50 = true := by decide
    have hz : Rfc9112.isDigit 48 = true := by decide
    have hr : ∀ b ∈ (⟨#[79, 75]⟩ : ByteArray).data.toList, Rfc9112.isReasonByte b = true := by
      decide
    have hm : responseFraming .get (Rfc9112.statusOf 50 48 48) .chunked = .chunked := by decide
    have hrun := h .get 50 48 48 hd hz hz ⟨#[79, 75]⟩ hr ChunkedCounter.fields ChunkedCounter.fields_ok
      (by decide) ChunkedCounter.framing_chunked (by decide) (by decide) (by decide) (by decide)
      (by decide) [ChunkedCounter.chunk] _ Rfc9112.Chunked.zeroB_run [] _ _
      Rfc9112.Chunked.trailerReads_crlf
      (by intro ch hch; rw [List.mem_singleton.mp hch]; exact ChunkedCounter.chunk_wf)
      (by simp) (by decide) (by decide)
    obtain ⟨head, hfh, hst, hb⟩ := finalHead_wire hd hz hz ⟨#[79, 75]⟩ hr ChunkedCounter.fields
      ChunkedCounter.fields_ok (by decide) .chunked ChunkedCounter.framing_chunked
      (isInterim_of_chunked hm) (Rfc9112.Chunked.bodyWireZ [ChunkedCounter.chunk]
        Rfc9112.Chunked.zeroB [] Rfc9112.crlfB) _
    unfold undecodingReader at hrun
    rw [hfh] at hrun
    simp only [hst, hb, hm, frameBody, Except.map] at hrun
    have := congrArg ByteArray.size (Prod.mk.inj (Except.ok.inj hrun)).2
    revert this
    decide

-- The response-side cases run in `clientcheck` (the parser is compiled code
-- the `#guard` interpreter cannot reach).

/--
  Parse a whole raw response, using `formality-parse`'s **proved** RFC 9112
  parser rather than splitting strings.

  This function previously did its own parsing, and it was wrong in three ways
  that no test in this package caught:

  1. `parseStatusLine` split the line on `" "` and **ignored the HTTP version
     entirely** — `garbage 200 OK` parsed happily, and so did `HTTP/9.9 200 OK`.
     `Rfc9112.httpVersion` accepts only major version 1 (and reads
     `HTTP/1.2`–`HTTP/1.9` as 1.1, rfc9110-6.2-6).

  2. `parseHeaders` split each line on `":"` and **silently dropped** any line
     without one, so a malformed header block became a shorter well-formed one
     instead of an error. `Rfc9112.headerLine` rejects it, and refuses a
     value containing CR or LF — closing the `Foo: bar\r\nEvil: x` injection.

  3. Body framing was decided by `headers.any (· contains "chunked")`, a
     substring test that matches `Transfer-Encoding: not-chunked`, and which
     ignored `Content-Length` altogether. `Rfc9112.framing` decides it
     once, rejects a message carrying both headers (RFC 9112 §6.3, the
     canonical smuggling primitive), and `responseHead_framing_unique` proves
     the stored answer *is* that decision — so no second caller can compute a
     different one.

  Now `parseResponseBytes` followed by a UTF-8 decode of the body, so the text
  and byte paths share one framing implementation.
-/
def parseResponse (method : Rfc9110.Method) (raw : ByteArray) : Except HttpError Response :=
  match parseResponseBytes method raw with
  | .error e => .error e
  | .ok r =>
    match String.fromUTF8? r.body with
    | none => .error (.decode "response body was not valid UTF-8")
    | some body => .ok { status := r.status, headers := r.headers, body }


/-- The text form of a byte response — `parseResponse`'s second half, so the
two paths decode a body identically. -/
def RawResponse.text (r : RawResponse) : Except HttpError Response :=
  match String.fromUTF8? r.body with
  | none => .error (.decode "response body was not valid UTF-8")
  | some body => .ok { status := r.status, headers := r.headers, body }

/-- The `Host` header for a request to `host:port` over `transport`: the
target URI's authority, so `host` alone on the scheme's default port (80
plaintext, 443 TLS) and `host:port` otherwise (RFC 9112 §3.2, RFC 9110 §7.2).

Until 2026-10-11 every request builder here wrote `Host: {host}` whatever the
port. A server on a non-default port that validates `Host` — exactly what a
DNS-rebinding defence does — then refused the request: the official Python MCP
SDK answered `421 Invalid Host header` to this stack's MCP client on
`127.0.0.1:18940`. The `#guard`s below pin both sides of the rule. -/
def hostHeader (transport : Tls.Transport) (host : String) (port : UInt16) : String :=
  if port == defaultPort transport then host else s!"{host}:{port}"
where
  /-- The scheme's default port: 443 for `https` (TLS), 80 for `http`. -/
  defaultPort : Tls.Transport → UInt16
    | .tls _ => 443
    | .plaintext _ => 80

/-- **rfc9112-3.2-4: `Host` is the target URI's authority** (RFC 9112 §3.2:
"a client MUST send a field value for Host that is identical to that authority
component"). The URI this client requests is `scheme://host[:port]/…`, written
in its RFC 3986 §6.2.3 normal form — the port omitted when it is the scheme's
default — and `Host` is that authority, character for character: `host` on the
default port … -/
theorem hostHeader_default (transport : Tls.Transport) (host : String) :
    hostHeader transport host (hostHeader.defaultPort transport) = host := by
  simp [hostHeader]

/-- … and `host:port` on any other. No userinfo: the client has none to send. -/
theorem hostHeader_explicit (transport : Tls.Transport) (host : String) (port : UInt16)
    (h : port ≠ hostHeader.defaultPort transport) :
    hostHeader transport host port = s!"{host}:{port}" := by
  simp [hostHeader, h]

#guard hostHeader (.plaintext "test") "h" 80 == "h"
#guard hostHeader (.plaintext "test") "127.0.0.1" 18940 == "127.0.0.1:18940"
#guard hostHeader (.tls Tls.Policy.default) "h" 443 == "h"
#guard hostHeader (.tls Tls.Policy.default) "h" 8443 == "h:8443"
-- The plaintext default is NOT the TLS one: port 443 over plaintext is explicit.
#guard hostHeader (.plaintext "test") "h" 443 == "h:443"

/-! ## Requests: one builder

**Every request this module sends is rendered by `Request.render`**, which is
`Rfc9112.Request.render` with the fields this builder owns added. That
renderer is proved (`Rfc9112.parseRequestHead_render`) to read back,
under the RFC 9112 parser this tree's own servers use, as exactly the request
that was built; `Request.render_reads_back` below restates it for this
builder.

Until 2026-10-20 there were four request builders here and in `Fetch`, each a
string interpolation. `getRequest`/`postRequest` checked nothing, so a path or
header value carrying CR LF split the request; `renderRequestBytes` refused CR
and LF but accepted a caller's own `Content-Length`, which then disagreed with
the one it computed — the very ambiguity `Rfc9112.framing` rejects on the
way in. The fix is not a fifth check but types in which neither defect has an
inhabitant:

* the target is a `Rfc9112.RequestTarget` (`origin-form`, RFC 9112
  §3.2.1: a `/`, then path and query — since 2026-11-07; VCHAR only before);
* a header is a `Header`: a `Std.Http.Header.Name` and `Value`, and **not** a
  `reservedNames` field — so it cannot be `Host`, `Content-Length`,
  `Transfer-Encoding`, `Connection` or `Upgrade`;
* `Host`, `Connection: close` and `Content-Length` are written by `wire`,
  from the authority, and from the body actually attached.

The functions taking `String`s (`getVia`, `postVia`, `exchangeVia`, …) are the
boundary: each runs its strings through the smart constructors once
(`Request.ofStrings`) and returns `HttpError.refused` rather than sending. -/

open Rfc9112 (RequestTarget Field)

/-- Fields the builder computes and a caller may not supply, each for a stated
attack:

* `host` — written once from the authority; a second `Host` is the
  routing-confusion input RFC 9112 §3.2 requires a server to refuse.
* `content-length`, `transfer-encoding` — the framing pair; a caller-supplied
  one can disagree with the body (request smuggling, RFC 9112 §6.3, §11.2).
* `connection` — `Connection` names hop-by-hop fields a proxy then deletes:
  `Connection: content-length` strips the framing in flight. And every request
  here is `close`-delimited on the response side (`readAll`).
* `upgrade` — switching protocols mid-connection (h2c smuggling); this client
  never upgrades.
* `te` — RFC 9112 §7.4: "A client MUST NOT send the chunked transfer coding
  name in TE" (rfc9112-7.4-1). This client accepts no transfer coding but
  chunked, which needs no `TE`, and sends no trailers it would announce with
  `TE: trailers`; so it sends no `TE` at all (`Request.fields_no_te`). Until
  2026-11-07 a caller could send `TE: chunked`.
* `user-agent` — written once from `Request.userAgent`, a typed product
  identifier (`UserAgent`): every request carries exactly one, and it is
  `name/version` with nothing else in it (RFC 9110 §10.1.5). Until 2026-11-07
  only the convenience paths (`withDefaults`) sent one, so an `exchangeVia`
  request went out with none, and a caller's could carry a
  comment, advertising or build detail.
* `via` — RFC 9110 §7.6.3: `Via` is what an intermediary adds for the hop it
  forwarded. This client forwards nothing, so a `Via` from it would record a
  hop that never happened; and with `user-agent` typed, it is the one
  remaining request field whose grammar has a `comment` (§5.6.5), so with both
  reserved the client generates no comment at all (rfc9110-5.6.4-3).
* `keep-alive`, `proxy-connection`, `trailer` — the rest of the hop-by-hop
  fields (RFC 9110 §7.6.1 names `Keep-Alive`, `Proxy-Connection`, `TE`,
  `Transfer-Encoding` and `Upgrade`; §6.6.2 makes `Trailer` announce trailer
  fields). This client keeps no connection alive, talks to no proxy and
  sends no trailers, so a caller's field of these names could only be wrong —
  and a `Keep-Alive` beside `Connection: close`, or a `Trailer` announcing
  fields that never come, is the disagreement a peer then resolves its own
  way. A server side reserving the same set makes the same choice.
  Until 2026-11-07 a caller could send each (`Request.fields_hop_by_hop`).
* `from` — RFC 9110 §10.1.2: an email address for the human user. This client
  sends none, ever (`Request.fields_no_from`): a contact address handed to
  every server a robot talks to is personal data given to third parties, and
  the RFC itself warns (§10.1.2-1) against sending one without the user's
  explicit configuration. Its SHOULD for robots (§10.1.2-2, "send a valid
  From") is declined on purpose, for privacy; a descriptive
  `User-Agent` (`UserAgent`) identifies the software instead. Until
  2026-11-09 a caller's header list could carry one. -/
def reservedNames : List String :=
  ["host", "content-length", "transfer-encoding", "connection", "upgrade", "te",
   "keep-alive", "proxy-connection", "trailer", "user-agent", "via", "from"]

/-- The hop-by-hop fields (RFC 9110 §7.6.1, plus `Trailer`, which describes
the framing of this message): control information about the connection or
the coding, never about the content. -/
def hopByHopNames : List String :=
  ["connection", "keep-alive", "proxy-connection", "te", "trailer",
   "transfer-encoding", "upgrade"]

/-- A request header a caller may send. -/
structure Header where
  name : Std.Http.Header.Name
  value : Std.Http.Header.Value
  notReserved : name.value ∉ reservedNames := by decide

namespace Header

/-- The smart constructor: the name is lowercased and must be a token, the
value must be exact `field-content`, and the name must not be reserved. -/
def ofStrings (name value : String) : Except Refusal Header :=
  match Field.name? name with
  | none => .error (.headerName name)
  | some n =>
    if hr : n.value ∈ reservedNames then .error (.reserved n.value)
    else match Field.value? value with
      | none => .error (.headerValue n.value)
      | some v => .ok { name := n, value := v, notReserved := hr }

/-- A caller's header is never a framing field. -/
def toField (h : Header) : Field where
  name := h.name
  value := h.value
  notFraming := ⟨fun e => h.notReserved (by rw [e]; decide),
                 fun e => h.notReserved (by rw [e]; decide)⟩

end Header

/-! ### Each name once (RFC 9110 §5.3, row `rfc9110-5.3-3`)

"A sender MUST NOT generate multiple field lines with the same name in a
message … unless that field's definition allows multiple field line values
to be recombined as a comma-separated list". Until 2026-11-10 this builder
reserved the fields it writes itself but let a caller's list name one field
twice (`Accept` and `accept`, two `X-Request-Id`s), and sent both.

Now a `Request`'s headers have **distinct names** (`Request.distinct`), the
builder's own fields are reserved (`reservedNames`), and so every rendered
request names each field once (`Request.render_names_distinct`). A caller's
list that repeats a name is refused before anything is dialled
(`Refusal.repeated`, `distinctHeadersOf`).

**No list field is excepted** — a Formality strengthening, declared here:
§5.3 would let a client repeat a list-valued field (`Accept`,
`Cache-Control`), but the repetition and the comma-joined line mean the same
thing, so refusing it costs a caller one `String.intercalate` and no peer
anything (strict in what we produce). It is a refinement: distinct names
imply no forbidden repetition. A response side makes the same choice, with
`Set-Cookie` its one exception; a request has no such field
(RFC 6265 §5.4: one `Cookie`). -/

/-- The names of a header list. A `Std.Http.Header.Name` is lower-case by
type, so equal names here are equal field names (RFC 9110 §5.1). -/
def names (hs : List Header) : List String := hs.map (·.name.value)

theorem nodup_one {α : Type} (a : α) : [a].Nodup := List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩

/-- The first name that occurs again later in the list, if any. -/
def firstRepeat? : List String → Option String
  | [] => none
  | n :: ns => if n ∈ ns then some n else firstRepeat? ns

theorem firstRepeat?_none : ∀ {l : List String}, firstRepeat? l = none → l.Nodup
  | [], _ => List.nodup_nil
  | n :: ns, h => by
    simp only [firstRepeat?] at h
    split at h
    · cases h
    · rename_i hn
      exact List.nodup_cons.mpr ⟨hn, firstRepeat?_none h⟩

/-! ### `User-Agent`: one product, written by the builder (RFC 9110 §10.1.5)

A `User-Agent` is "one or more product identifiers, each followed by zero or
more comments". The four SHOULDs and the MUST of §10.1.5 are about what a
sender puts in it — a header on each request, nothing nonessential in the
product identifier, nothing but a version in `product-version`, no needless
detail, few subproducts — and a free string satisfies none of them by
construction. So the client's `User-Agent` is not a string: it is ONE product,
a `token` name and a version that is numerals separated by dots, with no
comment and no subproduct. "Advertising or other nonessential information"
cannot be written in a `token` and a dotted numeral beyond the product's own
name — what the name says is the one judgement left to whoever chooses it. -/

/-- A `product-version` this client generates: numerals separated by single
dots (`1`, `0.1`, `4.35.0`) — "a version identifier" and nothing else
(§10.1.5: "A sender SHOULD NOT generate information in product-version that is
not a version identifier"). -/
def isVersionId (l : List Char) : Bool :=
  !l.isEmpty && l.all (fun c => c.isDigit || c == '.') &&
    l.head? != some '.' && l.getLast? != some '.' && !twoDots l
where
  twoDots : List Char → Bool
    | a :: b :: r => (a == '.' && b == '.') || twoDots (b :: r)
    | _ => false

#guard isVersionId "0.1".toList && isVersionId "1".toList && isVersionId "4.35.0".toList
#guard !isVersionId "".toList && !isVersionId "1.".toList && !isVersionId ".1".toList
#guard !isVersionId "1..2".toList && !isVersionId "1.0-beta".toList && !isVersionId "v1".toList

/-- The client's `User-Agent`: one product identifier, `product/version`. -/
structure UserAgent where
  product : String
  version : String
  productToken : Rfc9110.isToken product.toList = true := by decide
  versionId : isVersionId version.toList = true := by decide

namespace UserAgent

/-- The product identifier as sent: `product "/" version`. -/
def render (u : UserAgent) : String := u.product ++ "/" ++ u.version

/-- This client, when its caller names no other product. -/
def formalityTls : UserAgent := { product := "formality-tls", version := "0.1" }

/-- From strings, refused unless a `token` and a version identifier. -/
def ofStrings (product version : String) : Except Refusal UserAgent :=
  if hp : Rfc9110.isToken product.toList = true then
    if hv : isVersionId version.toList = true then .ok ⟨product, version, hp, hv⟩
    else .error (.userAgent product version)
  else .error (.userAgent product version)

/-- A character of a product identifier: a `tchar` or the `/`. -/
def productChar (c : Char) : Bool := Rfc9110.isTokenChar c || c == '/'

theorem tokenChar_ascii (c : Char) (h : Rfc9110.isTokenChar c = true) : c.toNat < 128 := by
  refine Nat.lt_of_not_ge fun hc => ?_
  have hc' : 128 ≤ c.val.toNat := hc
  have nle : ∀ d : Char, d.val.toNat < 128 → decide (c ≤ d) = false := fun d hd => by
    simp only [decide_eq_false_iff_not, Char.le_def, UInt32.le_iff_toNat_le]; omega
  have hne : ∀ d : Char, d.val.toNat < 128 → (c == d) = false := fun d hd => by
    simp only [beq_eq_false_iff_ne]; intro e; subst e; omega
  have : Rfc9110.isTokenChar c = false := by
    simp only [Rfc9110.isTokenChar, nle 'z' (by decide), nle 'Z' (by decide),
      nle '9' (by decide), hne '!' (by decide), hne '#' (by decide), hne '$' (by decide),
      hne '%' (by decide), hne '&' (by decide), hne '\'' (by decide), hne '*' (by decide),
      hne '+' (by decide), hne '-' (by decide), hne '.' (by decide), hne '^' (by decide),
      hne '_' (by decide), hne '`' (by decide), hne '|' (by decide), hne '~' (by decide),
      Bool.and_false, Bool.or_false]
  rw [this] at h; cases h

theorem productChar_ascii (c : Char) (h : productChar c = true) : c.toNat < 128 := by
  simp only [productChar, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | rfl
  · exact tokenChar_ascii c h
  · decide

/-- Every product-identifier character is a `field-vchar` — on all of ASCII. -/
theorem productChar_vchar_ascii : ∀ n, n < 128 → productChar (Char.ofNat n) = true →
    Std.Http.Internal.Char.fieldVchar (Char.ofNat n) = true := by
  decide

theorem productChar_vchar (c : Char) (h : productChar c = true) :
    Std.Http.Internal.Char.fieldVchar c = true := by
  have hc := productChar_ascii c h
  have e : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  rw [← e] at h ⊢
  exact productChar_vchar_ascii c.toNat hc h

theorem versionChar_productChar (c : Char) (h : (c.isDigit || c == '.') = true) :
    productChar c = true := by
  simp only [Char.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨h1, h2⟩ | rfl
  · have : ('0' ≤ c && c ≤ '9') = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩
    simp [productChar, Rfc9110.isTokenChar, this]
  · decide

/-- Every character of `render` is a product-identifier character. -/
theorem render_productChars (u : UserAgent) : u.render.toList.all productChar = true := by
  have hp := u.productToken
  have hv := u.versionId
  simp only [Rfc9110.isToken, isVersionId, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true] at hp hv
  simp only [render, String.toList_append, List.all_append, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun c hc => ?_, by decide⟩, fun c hc => versionChar_productChar c (hv.1.1.1.2 c hc)⟩
  simp [productChar, hp.2 c hc]

/-- **The rendered product identifier is a valid field value**, by its
characters: a `tchar` or `/` is a `field-vchar`, so the value is all
`field-content` and neither end is whitespace. -/
theorem render_valid (u : UserAgent) : Std.Http.Header.IsValidHeaderValue u.render := by
  have h := u.render_productChars
  rw [List.all_eq_true] at h
  have hv : ∀ c ∈ u.render.toList, Std.Http.Internal.Char.fieldVchar c = true :=
    fun c hc => productChar_vchar c (h c hc)
  refine ⟨?_, ?_, ?_⟩
  · rw [List.all_eq_true]; intro c hc
    simp [Std.Http.Internal.Char.fieldContent, hv c hc]
  · cases hx : u.render.toList.head? with
    | none => rfl
    | some c => exact hv c (List.mem_of_head? hx)
  · cases hx : u.render.toList.getLast? with
    | none => rfl
    | some c => exact hv c (List.mem_of_getLast? hx)

/-- The field value. -/
def value (u : UserAgent) : Std.Http.Header.Value := ⟨u.render, u.render_valid⟩

end UserAgent

#guard UserAgent.formalityTls.render == "formality-tls/0.1"
#guard (UserAgent.ofStrings "formality-fetch" "1").toOption.map (·.render) == some "formality-fetch/1"
#guard (UserAgent.ofStrings "Mozilla" "5.0 (X11)").toOption.isNone
#guard (UserAgent.ofStrings "a b" "1").toOption.isNone
#guard (UserAgent.ofStrings "tool" "1.0-beta+build.7").toOption.isNone

/-- A request, before the builder adds the fields it owns. -/
structure Request where
  method : Rfc9110.Method
  target : RequestTarget
  /-- Sent as `User-Agent` on every request (`Request.fields_userAgent`). -/
  userAgent : UserAgent := .formalityTls
  headers : List Header := []
  /-- `none`: no content and no `Content-Length` (RFC 9110 §8.6). -/
  body : Option ByteArray := none
  /-- **Each caller header names a different field** (RFC 9110 §5.3). With
  the builder's own names reserved, every request names each field once
  (`Request.render_names_distinct`). -/
  distinct : (names headers).Nodup := by decide
  /-- **No content for a method that anticipates none** — the invariant
  `Rfc9112.Request.contentAllowed` states, carried from the start so
  that rendering cannot be refused for it: a `GET`, `HEAD` or `DELETE` with a
  body has no inhabitant (RFC 9110 §9.3.1, §9.3.2, §9.3.5). Until 2026-11-07
  `exchangeVia` sent a `DELETE`'s body when one was given. -/
  contentAllowed : body.isSome = true → method.allowsRequestBody = true := by decide

/-- `Host`, from the authority. -/
def hostField (authority : Std.Http.Header.Value) : Field :=
  { name := .mk "host", value := authority }

/-- `User-Agent`, from the request's product. -/
def userAgentField (u : UserAgent) : Field :=
  { name := .mk "user-agent", value := u.value }

/-- `Connection: close` — the response is read until the peer closes. -/
def connectionClose : Field := { name := .mk "connection", value := .mk "close" }

/-- The fields on the wire, in order: `Host`, `User-Agent`, the caller's,
`Connection`. (`Content-Length` is appended by `Rfc9112.Request.render`.) -/
def Request.fields (authority : Std.Http.Header.Value) (r : Request) : List Field :=
  hostField authority :: userAgentField r.userAgent :: (r.headers.map Header.toField ++ [connectionClose])

/-- The checked wire request. -/
def Request.wire (authority : Std.Http.Header.Value) (r : Request) :
    Except Rfc9112.RequestError Rfc9112.Request :=
  Rfc9112.Request.make? r.method r.target (r.fields authority) r.body r.contentAllowed

/-- **The builder.** The bytes of `r` addressed to `authority`, or why not. -/
def Request.render (authority : Std.Http.Header.Value) (r : Request) : Except Refusal ByteArray :=
  match r.wire authority with
  | .ok w => .ok w.render
  | .error e => .error (.limits e)

/-! ### What is proved about the builder -/

/-- `make?` keeps what it was given. -/
theorem make?_fields {m t fs b hc w} (h : Rfc9112.Request.make? m t fs b hc = .ok w) :
    w.method = m ∧ w.target = t ∧ w.fields = fs ∧ w.body = b :=
  Rfc9112.Request.make?_fields h

/-- **Whatever the builder agrees to send reads back as the request built.**
Parsing `out` with `Rfc9112.parseRequestHead` succeeds, with this
request's method and target, the fields `Host`, `User-Agent`, the caller's
headers in order, `Connection` — and `Content-Length` of the body when there is one — and the
body framing the attached body's size. A corollary of
`Rfc9112.parseRequestHead_render`, about this function. -/
theorem Request.render_reads_back (a : Std.Http.Header.Value) (r : Request) (out : ByteArray)
    (h : r.render a = .ok out) :
    ∃ w : Rfc9112.Request,
      out = w.render ∧ Rfc9112.parseRequestHead out = .ok w.expectedHead ∧
      w.method = r.method ∧ w.target = r.target ∧ w.fields = r.fields a ∧ w.body = r.body := by
  unfold Request.render at h
  split at h
  · rename_i w hw
    cases h
    obtain ⟨hm, ht, hf, hb⟩ := make?_fields hw
    exact ⟨w, rfl, Rfc9112.parseRequestHead_render w, hm, ht, hf, hb⟩
  · cases h

/-- **rfc9112-7.4-1: no request carries `TE`** — and so none carries
`chunked` in one. The builder's fields are `Host`, `User-Agent`, the caller's
(none of which is a `reservedNames` field) and `Connection`; `Rfc9112.Request.render`
adds only `Content-Length`. -/
theorem Request.fields_no_te (a : Std.Http.Header.Value) (r : Request) :
    ∀ f ∈ r.fields a, f.name.value ≠ "te" := by
  intro f hf
  simp only [Request.fields, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | ⟨h, -, rfl⟩ | rfl
  · show "host" ≠ "te"; decide
  · show "user-agent" ≠ "te"; decide
  · intro he
    have he' : h.name.value = "te" := he
    exact h.notReserved (by simp [he', reservedNames])
  · show "connection" ≠ "te"; decide

/-- **rfc9110-10.1.2: no request carries `From`.** The builder writes none, and
no caller header can be one (`from` is a `reservedNames` field). So the client
never sends a user's address without configuration (10.1.2-1) — there is no
configuration that sends one — and robots send none (10.1.2-2, declined:
privacy). -/
theorem Request.fields_no_from (a : Std.Http.Header.Value) (r : Request) :
    ∀ f ∈ r.fields a, f.name.value ≠ "from" := by
  intro f hf
  simp only [Request.fields, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | ⟨h, -, rfl⟩ | rfl
  · show "host" ≠ "from"; decide
  · show "user-agent" ≠ "from"; decide
  · intro he
    have he' : h.name.value = "from" := he
    exact h.notReserved (by simp [he', reservedNames])
  · show "connection" ≠ "from"; decide

/-- **The framing is the body's, and the body is the body.** For whatever the
builder sends: the parser frames it as `Content-Length` of the attached body
(or as bodiless), and the bytes at that framing are exactly that body. No
caller input reaches the framing, because no caller input can be a framing
field. -/
theorem Request.render_framing (a : Std.Http.Header.Value) (r : Request) (out : ByteArray)
    (h : r.render a = .ok out) :
    ∃ head, Rfc9112.parseRequestHead out = .ok head ∧
      head.line.method = r.method.render.toUTF8 ∧
      head.line.target = r.target.value.toUTF8 ∧
      head.body = (match r.body with
                   | none => .none
                   | some b => .contentLength b.size) ∧
      ∀ b, r.body = some b → out.extract head.bodyStart (head.bodyStart + b.size) = b := by
  obtain ⟨w, rfl, hp, hm, ht, _, hb⟩ := r.render_reads_back a out h
  refine ⟨w.expectedHead, hp, by simp [Rfc9112.Request.expectedHead, hm],
    by simp [Rfc9112.Request.expectedHead, ht], ?_, ?_⟩
  · simp only [Rfc9112.Request.expectedHead, Rfc9112.Request.framing, hb]
    cases r.body <;> rfl
  · intro b hb'
    exact Rfc9112.render_body w b (hb.trans hb')

/-- **The client sends HTTP/1.1, always** (RFC 9110 §6.2: "a client SHOULD
send a request version equal to the highest version to which the client is
conformant", "MUST NOT send a version to which it is not conformant", and
"MAY send a lower request version" — declined). Whatever the builder sends
reads back, under the RFC 9112 parser, with version 1.1. -/
theorem Request.render_version (a : Std.Http.Header.Value) (r : Request) (out : ByteArray)
    (h : r.render a = .ok out) :
    ∃ head, Rfc9112.parseRequestHead out = .ok head ∧
      head.line.major = 1 ∧ head.line.minor = 1 := by
  obtain ⟨w, _, hp, -⟩ := r.render_reads_back a out h
  exact ⟨w.expectedHead, hp, rfl, rfl⟩

/-- **The one connection option the client sends is `close`** (RFC 9110
§7.6.1: "a sender MUST NOT send a connection option corresponding to a field
that is intended for all recipients of the content"). `Connection` is the last
field, its value `close`, and no caller header is a `Connection`, since
`connection` is a reserved name (`reservedNames`, `Header.ofStrings`). -/
theorem Request.fields_connection (a : Std.Http.Header.Value) (r : Request) :
    (r.fields a).getLast? = some connectionClose ∧
      ∀ h ∈ r.headers, h.name.value ≠ "connection" := by
  refine ⟨?_, fun h _ hc => h.notReserved (by rw [hc]; decide)⟩
  show ((hostField a :: userAgentField r.userAgent :: r.headers.map Header.toField) ++
    [connectionClose]).getLast? = _
  exact List.getLast?_concat

/-- **The only hop-by-hop field the client sends is its `Connection: close`**
(RFC 9112 §7, §9; RFC 9110 §7.6.1). No caller header is a hop-by-hop field —
each is a reserved name — and of the builder's own fields `Host` is not one
and `Connection` is the last. So rfc9110-7.6.1-1 ("When a field aside from
Connection is used to supply control information for or about the current
connection, the sender MUST list the corresponding field name within the
Connection header field") is vacuous for this client: there is no such field
to list. -/
theorem Request.fields_hop_by_hop (a : Std.Http.Header.Value) (r : Request) :
    (∀ h ∈ r.headers, h.name.value ∉ hopByHopNames) ∧
      ∀ f ∈ r.fields a, f.name.value ∈ hopByHopNames → f = connectionClose := by
  have hcall : ∀ h ∈ r.headers, h.name.value ∉ hopByHopNames := by
    intro h _ hm
    apply h.notReserved
    simp only [hopByHopNames, List.mem_cons, List.not_mem_nil, or_false] at hm
    simp only [reservedNames, List.mem_cons, List.not_mem_nil, or_false]
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> simp [h1]
  refine ⟨hcall, ?_⟩
  intro f hf hm
  simp only [Request.fields, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | ⟨h, hh, rfl⟩ | rfl
  · exact absurd hm (by show "host" ∉ hopByHopNames; decide)
  · exact absurd hm (by show "user-agent" ∉ hopByHopNames; decide)
  · exact absurd hm (hcall h hh)
  · rfl

/-- **Every request carries exactly one `User-Agent`, and it is the request's
product** (RFC 9110 §10.1.5: "A user agent SHOULD send a User-Agent header
field in each request"). The builder writes it from `Request.userAgent`, which
every `Request` has, and no caller header can be one (`user-agent` is a
`reservedNames` field) — so not the convenience paths only, as until
2026-11-07, but `exchangeVia`'s signed and binary requests too. -/
theorem Request.fields_userAgent (a : Std.Http.Header.Value) (r : Request) :
    (r.fields a).filter (·.name.value == "user-agent") = [userAgentField r.userAgent] := by
  have hcall : ∀ h ∈ r.headers, (h.toField.name.value == "user-agent") = false := by
    intro h _
    simp only [beq_eq_false_iff_ne]
    intro he
    exact h.notReserved (by
      have he' : h.name.value = "user-agent" := he
      simp [he', reservedNames])
  simp only [Request.fields, List.filter_cons, List.filter_append]
  rw [List.filter_eq_nil_iff.mpr (by
    intro f hf
    simp only [List.mem_map] at hf
    obtain ⟨h, hh, rfl⟩ := hf
    simpa using hcall h hh)]
  rfl

/-- **The `User-Agent` sent is one product, `name/version`**, with no comment
and no subproduct (RFC 9110 §10.1.5, §5.6.4): its value is the product's
`token`, a `/`, and numerals separated by dots — every character a `tchar` or
the `/`, so neither `(` nor a space, which a comment or a second product
would need, can occur. -/
theorem Request.userAgent_one_product (r : Request) :
    (userAgentField r.userAgent).value.value = r.userAgent.product ++ "/" ++ r.userAgent.version ∧
      Rfc9110.isToken r.userAgent.product.toList = true ∧
      isVersionId r.userAgent.version.toList = true ∧
      (userAgentField r.userAgent).value.value.toList.all UserAgent.productChar = true :=
  ⟨rfl, r.userAgent.productToken, r.userAgent.versionId, r.userAgent.render_productChars⟩

/-- `(` and space — what a comment or a second product needs — are not
product-identifier characters. -/
theorem UserAgent.productChar_no_comment :
    UserAgent.productChar '(' = false ∧ UserAgent.productChar ' ' = false := by decide

/-- **A request whose method anticipates no content is sent without any**
(rfc9110-9.3.1-1, 9.3.2-4, 9.3.5-2, 8.6): whatever the builder sends for a
`GET`, `HEAD`, `DELETE` (or `OPTIONS`, `CONNECT`, `TRACE`) reads back under
the RFC 9112 parser as bodiless — no `Content-Length`, not even `0`. By the
type: `Request.contentAllowed` leaves such a request no body to send. -/
theorem Request.render_bodiless (a : Std.Http.Header.Value) (r : Request) (out : ByteArray)
    (h : r.render a = .ok out) (hm : r.method.allowsRequestBody = false) :
    ∃ head, Rfc9112.parseRequestHead out = .ok head ∧ head.body = .none := by
  obtain ⟨head, hp, -, -, hb, -⟩ := r.render_framing a out h
  have hnone : r.body = none := by
    cases hr : r.body with
    | none => rfl
    | some b =>
      have := r.contentAllowed (by rw [hr]; rfl)
      rw [hm] at this; cases this
  exact ⟨head, hp, by rw [hb, hnone]⟩

/-- The names of the builder's fields: `host`, `user-agent`, the caller's,
`connection`. -/
theorem Request.fields_names (a : Std.Http.Header.Value) (r : Request) :
    (r.fields a).map (·.name.value) = "host" :: "user-agent" :: (names r.headers ++ ["connection"]) := by
  simp only [Request.fields, List.map_cons, List.map_append, List.map_map, List.map_nil, names]
  rfl

/-- **rfc9110-5.3-3: the builder's fields name each field once.** The
caller's names are distinct (`Request.distinct`), and none is `host`,
`user-agent` or `connection` (`reservedNames`), the three the builder adds. -/
theorem Request.fields_names_distinct (a : Std.Http.Header.Value) (r : Request) :
    ((r.fields a).map (·.name.value)).Nodup := by
  have hres : ∀ n ∈ names r.headers, n ∉ reservedNames := by
    intro n hn hr
    obtain ⟨h, -, rfl⟩ := List.mem_map.mp hn
    exact h.notReserved hr
  have hhost := hres "host"
  have hua := hres "user-agent"
  have hconn := hres "connection"
  rw [Request.fields_names]
  simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or]
  refine ⟨⟨by decide, fun h => hhost h (by decide), by decide⟩,
    ⟨fun h => hua h (by decide), by decide⟩, ?_⟩
  refine List.nodup_append.mpr ⟨r.distinct, nodup_one _, ?_⟩
  intro x hx y hy e
  simp only [List.mem_singleton] at hy
  subst hy; subst e
  exact hconn hx (by decide)

/-- **rfc9110-5.3-3, on the wire: every request this builder sends names
each field once.** Whatever `render` returns reads back under the RFC 9112
parser (`render_reads_back`) as a header block whose lines are exactly
`wireFields` (`Rfc9112.parseRequestHead_render`), and the names of those
lines are distinct: the builder's fields, then `Content-Length`, which no
field can be (`Rfc9112.Field.notFraming`). -/
theorem Request.render_names_distinct (a : Std.Http.Header.Value) (r : Request) (out : ByteArray)
    (h : r.render a = .ok out) :
    ∃ w : Rfc9112.Request,
      out = w.render ∧ Rfc9112.parseRequestHead out = .ok w.expectedHead ∧
      (w.wireFields.map (·.1)).Nodup := by
  obtain ⟨w, hout, hp, -, -, hf, -⟩ := r.render_reads_back a out h
  refine ⟨w, hout, hp, ?_⟩
  have hn : (w.fields.map (·.name.value)).Nodup := hf ▸ r.fields_names_distinct a
  have hutf : (w.fields.map (·.name.value.toUTF8)).Nodup := by
    have := List.Pairwise.map (S := fun a b : ByteArray => a ≠ b) String.toUTF8
      (fun x y hxy e => hxy (String.toByteArray_inj.mp e)) hn
    rw [List.map_map] at this
    exact this
  unfold Rfc9112.Request.wireFields
  rw [List.map_append, List.map_map]
  refine List.nodup_append.mpr ⟨hutf, ?_, ?_⟩
  · split <;> simp
  · intro x hx y hy e
    split at hy
    · cases hy
    · simp only [List.map_cons, List.map_nil, List.mem_singleton, Rfc9112.contentLengthWire] at hy
      subst hy; subst e
      obtain ⟨f, -, hfx⟩ := List.mem_map.mp hx
      have hcl : f.name.value = "content-length" := by
        have hb : f.name.value.toByteArray = "content-length".toByteArray := by
          simpa [Function.comp, Rfc9112.Field.wire] using hfx
        exact String.toByteArray_inj.mp hb
      exact f.notFraming.1 hcl

/-! ### From strings, once -/

/-- The `Host` value for `host:port` over `transport`, validated. -/
def authorityFor (transport : Tls.Transport) (host : String) (port : UInt16) :
    Except Refusal Std.Http.Header.Value :=
  let a := hostHeader transport host port
  match Field.value? a with
  | some v => .ok v
  | none => .error (.authority a)

/-- A request-target from a string. -/
def targetOf (s : String) : Except Refusal RequestTarget :=
  match RequestTarget.ofString? s with
  | some t => .ok t
  | none => .error (.target s)

/-- Headers from name/value strings, all or nothing. -/
def headersOf (hs : List (String × String)) : Except Refusal (List Header) :=
  hs.mapM fun (n, v) => Header.ofStrings n v

/-- The `Accept` the convenience functions have always sent, added only when
the caller did not send its own — so a caller that needs a specific `Accept`
(MCP's Streamable HTTP binding) sends one `Accept`, not two. (`User-Agent` was
a default here too until 2026-11-07; it is now the builder's, on every
request: `Request.fields_userAgent`.) -/
def withDefaults (hs : List Header) : List Header :=
  hs ++ (if hs.any (·.name.value == "accept") then [] else
    [{ name := .mk "accept", value := .mk "*/*" }])

/-- `withDefaults` adds an `Accept` only when there is none, so it keeps the
names distinct. -/
theorem withDefaults_distinct {hs : List Header} (h : (names hs).Nodup) :
    (names (withDefaults hs)).Nodup := by
  unfold withDefaults
  split
  · simpa using h
  · rename_i ha
    simp only [names, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨h, nodup_one _, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    intro e
    subst e
    obtain ⟨g, hg, hgn⟩ := List.mem_map.mp hx
    exact ha (List.any_eq_true.mpr ⟨g, hg, by simp [hgn]⟩)

/-- The request with the convenience `Accept` (`withDefaults`). -/
def Request.withDefaults (r : Request) : Request :=
  { r with headers := Http.withDefaults r.headers, distinct := withDefaults_distinct r.distinct }

/-- **Headers from strings, each name once**: `headersOf`, then refused at the
first repeated name. -/
def distinctHeadersOf (hs : List (String × String)) : Except Refusal { l : List Header // (names l).Nodup } := do
  let l ← headersOf hs
  match h : firstRepeat? (names l) with
  | some n => throw (.repeated n)
  | none => pure ⟨l, firstRepeat?_none h⟩

/-- A reader of caller headers: strings in, `Header`s or a refusal out. -/
abbrev HeaderReader := List (String × String) → Except Refusal (List Header)

/-- The property: whatever a reader admits names each field once. -/
def AdmitsDistinct (f : HeaderReader) : Prop :=
  ∀ hs out, f hs = .ok out → (names out).Nodup

/-- The reader `Request.ofStrings` uses. -/
def readDistinct : HeaderReader := fun hs => (distinctHeadersOf hs).map Subtype.val

theorem readDistinct_admitsDistinct : AdmitsDistinct readDistinct := by
  intro hs out h
  unfold readDistinct at h
  cases hd : distinctHeadersOf hs with
  | error e => simp [hd, Except.map] at h
  | ok l => simp only [hd, Except.map, Except.ok.injEq] at h; subst h; exact l.2

set_option maxRecDepth 100000 in
/-- **Until 2026-11-10**, `headersOf` alone: `X-Request-Id` and
`x-request-id` both admitted, both sent. -/
theorem headersOf_repeats :
    (headersOf [("X-Request-Id", "a"), ("x-request-id", "b")]).toOption.map names
      = some ["x-request-id", "x-request-id"] := by kernel_decide

/-- **`Formality.Spec`: no caller header list puts a name on the wire twice**
(RFC 9110 §5.3). The counter is the reader this builder used until
2026-11-10, `headersOf`, which admits `X-Request-Id` and `x-request-id`. -/
def distinctSpec : Formality.Spec HeaderReader where
  prop := AdmitsDistinct
  impl := readDistinct
  satisfies := readDistinct_admitsDistinct
  counter := headersOf
  rejects := by
    intro h
    have hs := headersOf_repeats
    cases hh : headersOf [("X-Request-Id", "a"), ("x-request-id", "b")] with
    | error e => rw [hh] at hs; cases hs
    | ok l =>
      rw [hh] at hs
      simp only [Except.toOption, Option.map_some, Option.some.injEq] at hs
      have := h _ _ hh
      rw [hs] at this
      simp at this


/-- Build a request from strings: the one place a `String` becomes a target or
a header. Content for a method that anticipates none is refused here
(`Refusal.content`), since `Request` cannot hold it; so is a header list that
names a field twice (`Refusal.repeated`, RFC 9110 §5.3), since `Request`
cannot hold that either (`Request.distinct`). -/
def Request.ofStrings (method : Rfc9110.Method) (target : String)
    (headers : List (String × String)) (body : Option ByteArray)
    (userAgent : UserAgent := .formalityTls) : Except Refusal Request := do
  let t ← targetOf target
  let hs ← distinctHeadersOf headers
  if hc : body.isSome = true → method.allowsRequestBody = true then
    pure { method, target := t, userAgent, headers := hs.1, distinct := hs.2, body, contentAllowed := hc }
  else throw (.content method)

/-! ### Sending: one session, and the connection a response came over

**Until 2026-11-11 the evidence stopped at the connector.** `Tls.connectWith`
returned a `ConnectionTo p host` — a value whose type says which host its
handshake checked — but `Tls.Conn` held a bare `TlsConn`, `exchangeOn` returned
a bare `RawResponse`, and that `Http.exchange` reads its response over a
connection authenticated for `host` held only because its body is
`exchangeOn (connectVia …)`: by definition, never stated. So RFC 9110 §4.3.4
("verify that the service's identity is an acceptable match for the URI's
origin server") was proved of the connectors and read off the code for the
request.

Now the evidence travels with the bytes, in two parts:

* **The host, by type.** A `Tls.Conn host` is a connection opened *to* `host`
  (its TLS case holds the handshake's `ConnectionTo p host`), and a response
  is a `Received host`: the response and the connection it was read from. An
  exchange that dials one host and reports another does not typecheck
  (mutation E1).
* **The connection, by `sessionSpec`.** Which of a host's connections a
  response is reported with is not a type: an exchange could read over one
  and report another. `session` — connect, write, read, close, parse — is
  written against any monad and any connection type, and `sessionSpec` shows
  that what it reports is the connection it read from, with a counter that
  reads over a second connection and reports the first.

`exchange_authenticated` puts them together: under a verifying transport,
every response `exchange` returns came over a connection whose peer is
authenticated for `host` — relative to `Tls.opensslVerifiesPeer`, which its
`#print axioms` lists (pinned in `PolicyAudit`).

What it does not cover: `exchange` takes the `Host` field (`authority`)
separately from the host it dials, because a signed request covers a
non-default port (SigV4). `requestVia` derives one from the other
(`authorityFor`), and `exchangeVia`'s callers pass them apart; that the
authority names the dialled host is theirs, by reading. -/

/-- What a session does to a connection of type `C`, in a monad `m`, with
errors `ε`. -/
structure Wire (m : Type → Type) (ε C : Type) where
  write : C → ByteArray → m (Except ε Unit)
  readAll : C → m (Except ε ByteArray)
  close : C → m Unit

/-- **One session**: open a connection with `connect`, write `bytes`, read to
the end, close, and read what came back with `parse` — returning the result
*with the connection it was read from*.

Written against any monad, connection type and error type, so that what it
reports is observable (`sessionSpec`). `exchangeOn` is this over `Tls.Conn`
in `IO`, and `Fetch.exchange` over a pinned `Tls.ConnectionTo`. -/
def session {m : Type → Type} [Monad m] {ε C R : Type} (w : Wire m ε C)
    (connect : m (Except ε C)) (bytes : ByteArray) (parse : ByteArray → Except ε R) :
    m (Except ε (C × R)) := do
  match ← connect with
  | .error e => pure (.error e)
  | .ok c =>
    match ← w.write c bytes with
    | .error e => do w.close c; pure (.error e)
    | .ok () =>
      let got ← w.readAll c
      w.close c
      match got with
      | .error e => pure (.error e)
      | .ok raw => pure ((parse raw).map (c, ·))

/-- **In `IO`, a session's result carries a connection its connector
returned**: whatever `connect`'s successes satisfy, the connection reported
with every response satisfies. -/
theorem session_yields {ε C R : Type} (w : Wire IO ε C) {connect : IO (Except ε C)}
    {Q : C → Prop} (h : Formality.Yields Q connect) (bytes : ByteArray)
    (parse : ByteArray → Except ε R) :
    Formality.Yields (fun cr : C × R => Q cr.1) (session w connect bytes parse) := by
  unfold session
  refine .bindOk connect h _ fun r hr => ?_
  cases r with
  | error e => exact .error e
  | ok c =>
    have hc := hr c rfl
    refine .bind _ _ fun wr => ?_
    cases wr with
    | error e => exact .bind _ _ fun _ => .error e
    | ok u =>
      cases u
      refine .bind _ _ fun got => .bind _ _ fun _ => ?_
      cases got with
      | error e => exact .error e
      | ok raw =>
        dsimp only
        cases parse raw with
        | error e => exact .error e
        | ok resp => exact Formality.Yields.ok (P := fun cr : C × R => Q cr.1) (c, resp) hc

/-! #### `sessionSpec`: a response is reported with the connection it was read over

`exchangeOn_over` says the reported connection is one `connect` returned. A
session could call `connect` twice — a retry after a failed read, say — read
over the second connection and report the first, and every result would
still carry a connection to `host` that `connect` returned. Under a connector
that can return different connections (`Tls.connectFirst` over several
attempts, a vetted dial over several addresses) that reports a peer the
bytes did not come from. So what `session` reports is observed, in a model
where each connection is a number and the wire records which ones were read
from. -/

namespace SessionModel

/-- The model's monad: the next connection's number, and the connections read
from, in order. -/
abbrev M := StateM (Nat × List Nat)

/-- A connector that opens a new connection each time it is run. -/
def connect : M (Except Unit Nat) := modifyGet fun (n, rs) => (.ok n, (n + 1, rs))

/-- A wire that records each connection it reads from, and reads nothing. -/
def wire : Wire M Unit Nat where
  write _ _ := pure (.ok ())
  readAll c := modifyGet fun (n, rs) => (.ok .empty, (n, rs ++ [c]))
  close _ := pure ()

end SessionModel

/-- A session, as a caller sees one: `session`'s type. -/
abbrev Session : Type 1 :=
  ∀ {m : Type → Type} [Monad m] {ε C R : Type},
    Wire m ε C → m (Except ε C) → ByteArray → (ByteArray → Except ε R) → m (Except ε (C × R))

/-- **The property: a success reports the one connection read over.** In the
model, every successful run read exactly once, and from the connection it
reports. -/
def ReportsWhatItRead (s : Session) : Prop :=
  ∀ (bytes : ByteArray) (c : Nat) (st : Nat × List Nat),
    (s SessionModel.wire SessionModel.connect bytes (fun _ => .ok ())).run (0, []) = (.ok (c, ()), st) →
      st.2 = [c]

/-- **The counter: a session that dials twice, reads over the second
connection and reports the first** — the retry that keeps the connection it
first opened as the one it answers for. Not called anywhere. -/
def redialingSession : Session := fun w connect bytes parse => do
  match ← connect with
  | .error e => pure (.error e)
  | .ok first =>
    match ← connect with
    | .error e => pure (.error e)
    | .ok second =>
      match ← w.write second bytes with
      | .error e => do w.close second; pure (.error e)
      | .ok () =>
        let got ← w.readAll second
        w.close second
        match got with
        | .error e => pure (.error e)
        | .ok raw => pure ((parse raw).map (first, ·))

theorem session_reportsWhatItRead : ReportsWhatItRead @session := by
  intro bytes c st h
  have hrun : (session SessionModel.wire SessionModel.connect bytes (fun _ => .ok ())).run (0, [])
      = (.ok (0, ()), (1, [0])) := rfl
  rw [hrun] at h
  cases h
  rfl

/-- **The session reports the connection it read over, with teeth.** The impl
is `session`, which `exchangeOn` and `Fetch.exchange` run; the counter reads
over a second connection and reports the first, and is rejected. -/
def sessionSpec : Formality.Spec Session where
  prop := ReportsWhatItRead
  impl := @session
  satisfies := session_reportsWhatItRead
  counter := redialingSession
  rejects := by
    intro h
    have hrun : (redialingSession SessionModel.wire SessionModel.connect .empty
        (fun _ => .ok ())).run (0, []) = (.ok (0, ()), (2, [1])) := rfl
    have := h _ _ _ hrun
    cases this

/-! ### What the bytes look like

The theorems are the guarantee; these show the rendering, and pin the order of
the fields. -/

private def renderStrings (m : Rfc9110.Method) (target : String)
    (headers : List (String × String)) (body : Option ByteArray) : Option String := do
  let a ← Field.value? "h.example"
  let r ← (Request.ofStrings m target headers body).toOption
  let bytes ← (Request.render a r.withDefaults).toOption
  String.fromUTF8? bytes

#guard renderStrings .get "/p" [] none == some (
  "GET /p HTTP/1.1\r\nhost: h.example\r\nuser-agent: formality-tls/0.1\r\n" ++
  "accept: */*\r\nconnection: close\r\n\r\n")

#guard renderStrings .get "/p" [("Authorization", "Bearer T")] none == some (
  "GET /p HTTP/1.1\r\nhost: h.example\r\nuser-agent: formality-tls/0.1\r\n" ++
  "authorization: Bearer T\r\naccept: */*\r\nconnection: close\r\n\r\n")

-- 3 is the UTF-8 byte count of `a=b`; `é` would count 2.
#guard renderStrings .post "/t" [("Content-Type", "application/x-www-form-urlencoded")]
    (some "a=b".toUTF8) == some (
  "POST /t HTTP/1.1\r\nhost: h.example\r\nuser-agent: formality-tls/0.1\r\n" ++
  "content-type: application/x-www-form-urlencoded\r\naccept: */*\r\n" ++
  "connection: close\r\ncontent-length: 3\r\n\r\na=b")

-- A caller's own `Accept` replaces the default rather than joining it.
#guard renderStrings .post "/mcp" [("Accept", "application/json, text/event-stream")]
    (some .empty) == some (
  "POST /mcp HTTP/1.1\r\nhost: h.example\r\nuser-agent: formality-tls/0.1\r\n" ++
  "accept: application/json, text/event-stream\r\nconnection: close\r\n" ++
  "content-length: 0\r\n\r\n")

-- Refused, not rendered: each of the three defects the audit found.
#guard (Request.ofStrings .get "/k\r\nX: y" [] none).toOption.isNone
#guard (Request.ofStrings .get "/k" [("x-evil", "a\r\nInjected: 1")] none).toOption.isNone
#guard (Request.ofStrings .post "/k" [("Content-Length", "0")] (some "ab".toUTF8)).toOption.isNone
#guard (Request.ofStrings .post "/k" [("Transfer-Encoding", "chunked")] none).toOption.isNone
#guard (Request.ofStrings .get "/k" [("Host", "evil.example")] none).toOption.isNone
#guard (authorityFor (.plaintext "test") "h\r\nX: y" 80).toOption.isNone
-- Content where the method anticipates none (RFC 9110 §9.3), refused before a byte.
#guard (Request.ofStrings .get "/k" [] (some "x".toUTF8)).toOption.isNone
#guard (Request.ofStrings .head "/k" [] (some .empty)).toOption.isNone
#guard (Request.ofStrings .delete "/k" [] (some "{}".toUTF8)).toOption.isNone
#guard (Request.ofStrings .put "/k" [] (some "x".toUTF8)).toOption.isSome
-- `User-Agent` and `Via` are the builder's (RFC 9110 §10.1.5, §7.6.3).
#guard (Request.ofStrings .get "/k" [("User-Agent", "Mozilla/5.0 (evil)")] none).toOption.isNone
#guard (Request.ofStrings .get "/k" [("Via", "1.1 proxy")] none).toOption.isNone
-- Every request carries one: a request built with no headers at all.
#guard renderStrings .get "/p" [("accept", "*/*")] none == some (
  "GET /p HTTP/1.1\r\nhost: h.example\r\nuser-agent: formality-tls/0.1\r\n" ++
  "accept: */*\r\nconnection: close\r\n\r\n")

/-! ## The property has teeth: `Formality.Spec`

`Request.render_framing` is true of the builder. That alone does not show it
*says* anything — a property every builder satisfies would be true of this one
too. So it is restated over builders, and the design this one replaced is
exhibited failing it. -/

/-- A request builder as a caller sees it: the caller's headers and a body in,
the bytes it would send out — or `none`, a refusal. Method `POST`, target `/t`
and authority `h` are fixed: the property is about what a caller controls. -/
abbrev Builder := List (String × String) → ByteArray → Option ByteArray

/-- **Whatever the builder agrees to send, the proved RFC 9112 parser frames as
exactly the body it was handed** — `Content-Length` of that body, and that
body at the framed position. Refusing is always allowed. -/
def FramesBodyFaithfully (B : Builder) : Prop :=
  ∀ hs body out, B hs body = some out →
    ∃ head, Rfc9112.parseRequestHead out = .ok head ∧
      head.body = .contentLength body.size ∧
      out.extract head.bodyStart (head.bodyStart + body.size) = body

/-- This module's builder, at that signature. -/
def builder : Builder := fun hs body =>
  ((Request.ofStrings .post "/t" hs (some body)).bind (·.render (.mk "h"))).toOption

theorem Request.ofStrings_body {m t hs b u r} (h : Request.ofStrings m t hs b u = .ok r) :
    r.body = b := by
  unfold Request.ofStrings at h
  cases ht : targetOf t with
  | error e => simp [ht] at h; cases h
  | ok t' =>
    cases hh : distinctHeadersOf hs with
    | error e => simp [ht, hh] at h; cases h
    | ok hs' =>
      simp only [ht, hh] at h
      split at h
      · cases h; rfl
      · cases h

theorem builder_faithful : FramesBodyFaithfully builder := by
  intro hs body out h
  unfold builder at h
  cases hr : Request.ofStrings .post "/t" hs (some body) with
  | error e => rw [hr] at h; cases h
  | ok r =>
    rw [hr] at h
    have hrender : r.render (.mk "h") = .ok out := by
      cases hx : r.render (.mk "h") with
      | error e => simp [hx, Except.bind, Except.toOption] at h
      | ok o => simp [hx, Except.bind, Except.toOption] at h; rw [h]
    have hb := Request.ofStrings_body hr
    obtain ⟨head, hp, _, _, hframe, hbody⟩ := r.render_framing _ out hrender
    refine ⟨head, hp, ?_, hbody body hb⟩
    rw [hframe, hb]

/-- No CR, LF or NUL — the check `renderRequestBytes` made (over `toList`, which
the kernel evaluates on a literal; `String.any` it does not). -/
def lineSafe (s : String) : Bool :=
  !s.toList.any (fun c => c == '\r' || c == '\n' || c == '\x00')

/-- **The design this replaced**, `renderRequestBytes` (until 2026-10-20): it
refused CR, LF and NUL and a colon in a name, then wrote the caller's headers
and a computed `Content-Length` after them. Its own docstring said a caller
"cannot send a `Content-Length` that disagrees with the body" — but nothing
stopped the caller sending one *as a header*. Written here in the renderer's
pieces; the `#guard` checks it produces the old function's bytes. -/
def legacyBuilder : Builder := fun hs body =>
  if hs.all (fun (k, v) => lineSafe k && lineSafe v && !k.toList.contains ':') then
    some (Rfc9112.requestLineBytes "POST".toUTF8 "/t".toUTF8 ++
      (Rfc9112.fieldsBytes (("Host".toUTF8, "h".toUTF8) ::
          (hs.map (fun (k, v) => (k.toUTF8, v.toUTF8)) ++
           [("Content-Length".toUTF8, (toString body.size).toUTF8),
            ("Connection".toUTF8, "close".toUTF8)]))
        ++ Rfc9112.crlfB) ++ body)
  else none

-- The old function's own test vector, byte for byte.
#guard legacyBuilder [("x-amz-date", "D")] "ab".toUTF8 ==
  some ("POST /t HTTP/1.1\r\nHost: h\r\nx-amz-date: D\r\nContent-Length: 2\r\nConnection: close\r\n\r\nab".toUTF8)

namespace LegacyCounter
open Rfc9112

/-- `bytesEq` as a decidable list equality, so the kernel can evaluate it on
literals. -/
theorem bytesEq_eq (a b : ByteArray) : bytesEq a b = decide (a.data.toList = b.data.toList) := by
  unfold bytesEq
  rw [Parse.BytesTheory.toList_eq_data_toList, Parse.BytesTheory.toList_eq_data_toList]
  cases h : (a.data.toList == b.data.toList) <;> simp_all

/-- The field lines the legacy builder writes for a caller who sends
`Content-Length: 0` with a two-byte body. -/
def fields : List (ByteArray × ByteArray) :=
  [("Host".toUTF8, "h".toUTF8), ("Content-Length".toUTF8, "0".toUTF8),
   ("Content-Length".toUTF8, "2".toUTF8), ("Connection".toUTF8, "close".toUTF8)]

theorem fields_ok : ∀ f ∈ fields, NameTok f.1 ∧ ValueOk f.2 := by
  unfold fields NameTok ValueOk; decide

theorem getAll_cl : Headers.getAll (fields.map toHeaderL).toArray nmContentLength
    = #["0".toUTF8, "2".toUTF8] := by
  unfold Headers.getAll
  simp only [List.foldl_toArray', fields, List.map, List.foldl, toHeaderL, bytesEq_eq, lowerB,
    Array.toList_map, nmContentLength_eq]
  decide

theorem getAll_te : Headers.getAll (fields.map toHeaderL).toArray nmTransferEncoding = #[] := by
  unfold Headers.getAll
  simp only [List.foldl_toArray', fields, List.map, List.foldl, toHeaderL, bytesEq_eq, lowerB,
    Array.toList_map, nmTransferEncoding_eq]
  decide

/-- Two `Content-Length`s, `0` and `2`: RFC 9112 §6.3's CL.CL smuggling input,
which `framing` refuses. -/
theorem framing_refuses :
    framing (fields.map toHeaderL).toArray
      = .error (.conflictingContentLength "0".toUTF8 "2".toUTF8) :=
  framing_two_contentLength_conflict _ _ _ getAll_cl (by simp [getAll_te])
    (by rw [bytesEq_eq]; decide)

end LegacyCounter

/-- **The spec.** This builder frames every body it sends faithfully; the one
it replaced does not — a caller's `Content-Length: 0` beside a two-byte body
goes out as two `Content-Length` fields, which the proved parser refuses as
request smuggling (and a lenient server, taking the first, reads an empty body
and then `ab` as the start of the next request). -/
def requestSafetySpec : Formality.Spec Builder where
  prop := FramesBodyFaithfully
  impl := builder
  satisfies := builder_faithful
  counter := legacyBuilder
  rejects := by
    intro h
    have hrun : legacyBuilder [("Content-Length", "0")] "ab".toUTF8 = some
        (Rfc9112.requestLineBytes "POST".toUTF8 "/t".toUTF8 ++
          (Rfc9112.fieldsBytes LegacyCounter.fields ++ Rfc9112.crlfB) ++ "ab".toUTF8) := by
      unfold legacyBuilder
      rw [ite_eq_left (by decide)]
      rfl
    obtain ⟨head, hp, _⟩ := h _ _ _ hrun
    rw [Rfc9112.parseRequestHead_framing_error _ _
      (by decide) (by decide) LegacyCounter.fields LegacyCounter.fields_ok (by decide) _ _
      LegacyCounter.framing_refuses] at hp
    cases hp

/-! ## Axioms

What the builder's guarantee rests on: the kernel's three, and nothing from
`c/tls.c` — rendering is pure. Checked by fl-audit (`#print axioms` refuses
inside a module). -/


end Http
