-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient.RoundTrip
public import HttpClient.Reach
public import Effects.Declared
public import KernelDecide
public meta import KernelDecide

public section
@[expose] section

/-!
# `HttpClient.Declared` — outbound HTTP as a declared primitive: `http.fetch`

The Worker's outbound `fetch` is a **declared** primitive
(`Effects.Declared`): its operation crosses a host boundary as bytes, by name,
and the host performs it — natively through `HttpClient.Live`, on a Worker
through the platform's own `fetch`. This module is its pure half: the
operation, the answer, their codecs, and the ONE function that turns an
answer into a reply on either host.

## The operation is a prepared request, re-validated when read

What crosses is a `Call r` — a `Wire` (a draft and the proof its credential
is bound to its endpoint's origin) at a reach — so the guarantees `prepare`
established hold of what the other host reads. The decoder does not trust
the bytes: it re-reads each part by the rule that admits it, and **re-runs
`prepare`**:

* the endpoint through **`Endpoint.parse`** — lawful because
  of the round trip `Endpoint.parse_url`, and strict because it refuses a
  URL that parses but is not the endpoint's own spelling (`endpointOf`);
* each header name and value through the field rules (`Std.Http`'s
  `IsValidHeaderName`, lower case, `IsValidHeaderValue`, not reserved);
* the credential's `Authorization` value through `AuthHeaders.Authorization.parse`
  (`Material.field_parses` is its round trip), its audience as origins;
* the request's invariants (distinct names, no credential among them, a body
  only where the method allows one, not `TRACE`/`CONNECT`) by deciding them;
* and the draft through **`prepare`**, so a credential whose audience does
  not hold the endpoint's origin is refused at decode, as it is at send.

Every one of these is a `Codec.refine` of a plain codec by a partial
inverse; `dec_enc` (`Effects.Codec`'s law) is each part's round trip, and
`enc_dec` (strictness) is by construction.

## The answer is what a platform's fetch reports; the reply is Lean's

`Answer` is a status, the response's fields in order and its body — or a
failure, by the class a caller acts on. **`Answer.reply`** is the one
classifier on both hosts: the body bound (`Limits.maxBodyBytes`), a 3xx as an
unfollowed redirect whose `Location` is resolved against the endpoint's URL
and parsed as a peer endpoint, otherwise the response — the same
`Reply.ofResponse` `HttpClient.classify` uses for bytes it parsed itself. So
a host is trusted to report what the peer sent, never to decide what it
means.

The failure classes are coarser than `HttpClient.Failure`'s typed payloads:
a platform `fetch` reports a network error as one `TypeError`, so a Worker
answers `failed` (may have been sent) where the native host can say
`untrusted`, `forbidden` or `notSent`. Stated, not hidden: `Answer.Class`.
-/

/-! `Effects.Codec.refine` — a codec refined by a partial inverse — was declared
here in `Effects`' namespace until the proposed move was made: it lives in
formality-effects now (`Effects/Codec.lean`), where the cryptographic wire
needed the same combinator and wrote the same definition. -/

namespace HttpClient

open Effects (Codec)
open Rfc9110 (Method)

namespace Declared

/-! ## The endpoint, by its URL -/

/-- `false` for an operator's URL, `true` for a peer's. -/
def Provenance.toBool : Provenance → Bool
  | .operator => false
  | .peer => true

def Provenance.ofBool : Bool → Provenance
  | false => .operator
  | true => .peer

def provenanceCodec : Codec Provenance :=
  Codec.bool.iso Provenance.ofBool Provenance.toBool (by intro b; cases b <;> rfl) (by intro p; cases p <;> rfl)

/-- **The decoder's endpoint rule**: `Endpoint.parse` under the provenance
read, and only the endpoint's own spelling (`url`) — the strictness a codec
needs (one value, one encoding). -/
def endpointOf (x : Provenance × String) : Option ((p : Provenance) × Endpoint p) :=
  match Endpoint.parse x.1 x.2 with
  | .ok e => if e.url = x.2 then some ⟨x.1, e⟩ else none
  | .error _ => none

/-- **An endpoint, as its provenance and URL; read back through `parse`.**
`dec_enc` is `Endpoint.parse_url`. -/
def endpointCodec : Codec ((p : Provenance) × Endpoint p) :=
  (provenanceCodec.prod Codec.string).refine endpointOf (fun e => (e.1, e.2.url))
    (fun ⟨p, e⟩ => by simp [endpointOf, e.parse_url])
    (fun ⟨p, s⟩ ⟨q, e⟩ h => by
      simp only [endpointOf] at h
      split at h
      · rename_i e' _
        split at h
        · rename_i hs
          cases h
          simp [hs]
        · cases h
      · cases h)

/-! ## The request -/

theorem Method.parse?_render (m : Method) : Method.parse? m.render = some m := by
  cases m <;> rfl

theorem Method.render_of_parse? {s : String} {m : Method} (h : Method.parse? s = some m) : m.render = s := by
  unfold Method.parse? at h
  split at h <;> cases h <;> rfl

/-- A method, as its token (RFC 9110 §9.1). -/
def methodCodec : Codec Method :=
  Codec.string.refine Method.parse? Method.render Method.parse?_render
    (fun _ _ h => Method.render_of_parse? h)

/-- A header field from its name and value, by the field rules — never
lower-cased or trimmed (`Rfc9112.Field.name?` lower-cases; a decoder
that did would accept two spellings of one field). -/
def headerOf (x : String × String) : Option Http.Header :=
  if hn : Std.Http.Header.IsValidHeaderName x.1 ∧ Std.Http.Internal.IsLowerCase x.1 then
    if hv : Std.Http.Header.IsValidHeaderValue x.2 then
      if hr : x.1 ∉ Http.reservedNames then some ⟨⟨x.1, hn.1, hn.2⟩, ⟨x.2, hv⟩, hr⟩ else none
    else none
  else none

def headerCodec : Codec Http.Header :=
  (Codec.string.prod Codec.string).refine headerOf (fun h => (h.name.value, h.value.value))
    (fun ⟨⟨n, hn, hl⟩, ⟨v, hv⟩, hr⟩ => by
      simp only [headerOf]
      rw [dite_eq_left ⟨hn, hl⟩, dite_eq_left hv, dite_eq_left hr])
    (fun x h e => by
      unfold headerOf at e
      split at e
      · split at e
        · split at e
          · cases e; rfl
          · cases e
        · cases e
      · cases e)

def userAgentOf (x : String × String) : Option Http.UserAgent :=
  if hp : Rfc9110.isToken x.1.toList = true then
    if hv : Http.isVersionId x.2.toList = true then some ⟨x.1, x.2, hp, hv⟩ else none
  else none

def userAgentCodec : Codec Http.UserAgent :=
  (Codec.string.prod Codec.string).refine userAgentOf (fun u => (u.product, u.version))
    (fun ⟨p, v, hp, hv⟩ => by simp [userAgentOf, hp, hv])
    (fun x u e => by
      unfold userAgentOf at e
      split at e
      · split at e
        · cases e; rfl
        · cases e
      · cases e)

def limitsCodec : Codec Limits :=
  (Codec.nat.prod (Codec.nat.prod Codec.nat)).iso
    (fun x => ⟨x.1, x.2.1, x.2.2⟩) (fun l => (l.maxHeadBytes, l.maxBodyBytes, l.deadlineMs))
    (fun _ => rfl) (fun _ => rfl)

/-- The request's parts, before its invariants are decided. -/
abbrev RequestParts := Method × Http.UserAgent × List Http.Header × Option ByteArray × Limits

def requestOf (x : RequestParts) : Option Request :=
  let (m, ua, hs, b, l) := x
  if hd : (Http.names hs).Nodup then
    if hc : b.isSome = true → m.allowsRequestBody = true then
      if hn : ∀ h ∈ hs, h.name.value ≠ "authorization" then
        if hs' : sendable m = true then
          some { method := m, userAgent := ua, headers := hs, distinct := hd, body := b, limits := l,
                 contentAllowed := hc, noCredential := hn, isSendable := hs' }
        else none
      else none
    else none
  else none

def requestParts (r : Request) : RequestParts := (r.method, r.userAgent, r.headers, r.body, r.limits)

def requestCodec : Codec Request :=
  (methodCodec.prod (userAgentCodec.prod (headerCodec.list.prod
    ((Codec.option Codec.bytes).prod limitsCodec)))).refine requestOf requestParts
    (fun r => by
      have hc := r.contentAllowed
      have hn := r.noCredential
      simp only [requestOf, requestParts, r.distinct, r.isSendable, ↓reduceDIte]
      rw [dite_eq_left hc, dite_eq_left (show ∀ h ∈ r.headers, ¬ h.name.value = "authorization" from hn)])
    (fun x r e => by
      obtain ⟨m, ua, hs, b, l⟩ := x
      simp only [requestOf] at e
      split at e
      · split at e
        · split at e
          · split at e
            · cases e; rfl
            · cases e
          · cases e
        · cases e
      · cases e)

/-! ## The credential -/

/-- Credential material from its `Authorization` value: the mint
`Material.ofAuthorizationValue`, which the declared fetch's codec is the only
caller of (`HttpClient.Declared.materialCodec`). -/
abbrev materialOf (s : String) : Option Material := Material.ofAuthorizationValue s

/-- A material is what that mint reads from its own field. -/
theorem materialOf_field (m : Material) : materialOf m.field.value.value = some m :=
  Material.ofAuthorizationValue_field m

theorem materialOf_value {s : String} {m : Material} (h : materialOf s = some m) :
    m.field.value.value = s :=
  Material.ofAuthorizationValue_value h

/-- Credential material, as its `Authorization` value. -/
def materialCodec : Codec Material :=
  Codec.string.refine materialOf (fun m => m.field.value.value) materialOf_field
    (fun _ _ h => materialOf_value h)

/-! ### Origins and the credential's audience -/

def schemeCodec : Codec Scheme :=
  Codec.bool.iso (fun b => if b then .http else .https) (· == .http)
    (by intro b; cases b <;> rfl) (by intro s; cases s <;> rfl)

def HostValue.toSum : Rfc3986.HostValue → (Nat ⊕ Nat) ⊕ (String ⊕ String)
  | .ipv4 n => .inl (.inl n)
  | .ipv6 n => .inl (.inr n)
  | .ipvFuture s => .inr (.inl s)
  | .regName s => .inr (.inr s)

def HostValue.ofSum : (Nat ⊕ Nat) ⊕ (String ⊕ String) → Rfc3986.HostValue
  | .inl (.inl n) => .ipv4 n
  | .inl (.inr n) => .ipv6 n
  | .inr (.inl s) => .ipvFuture s
  | .inr (.inr s) => .regName s

/-- A host value, as a tagged choice of its four kinds (RFC 3986 §7.4's numeric
values; a name as normalized). -/
def hostValueCodec : Codec Rfc3986.HostValue :=
  ((Codec.nat.sum Codec.nat).sum (Codec.string.sum Codec.string)).iso HostValue.ofSum HostValue.toSum
    (by intro x; rcases x with (_ | _) | (_ | _) <;> rfl) (by intro h; cases h <;> rfl)

def uint16Codec : Codec UInt16 :=
  (Codec.natLt 65536).iso (fun n => UInt16.ofNatLT n.1 n.2) (fun u => ⟨u.toNat, u.toNat_lt⟩)
    (fun _ => rfl) (fun u => by simp)

def originCodec : Codec Origin :=
  (schemeCodec.prod (hostValueCodec.prod uint16Codec)).iso (fun x => ⟨x.1, x.2.1, x.2.2⟩)
    (fun o => (o.scheme, o.host, o.port)) (fun _ => rfl) (fun _ => rfl)

def credentialOf (x : List Origin × Material) : Option Credential :=
  if h : x.1 ≠ [] then some ⟨x.1, h, x.2⟩ else none

/-- A credential: its audience and its material; an empty audience refused. -/
def credentialCodec : Codec Credential :=
  (originCodec.list.prod materialCodec).refine credentialOf (fun c => (c.audience, c.material))
    (fun ⟨a, h, m⟩ => by simp only [credentialOf]; rw [dite_eq_left h])
    (fun x c e => by
      unfold credentialOf at e
      split at e
      · cases e; rfl
      · cases e)

/-! ## The prepared request: re-read, then `prepare` again -/

/-- A draft's parts: the endpoint with its provenance, the request, the
credential. -/
abbrev WireParts := ((p : Provenance) × Endpoint p) × Request × Option Credential

/-- **The decoder's last step is `prepare`**: the parts are bound again, so a
credential whose audience does not hold the endpoint's origin is refused here
as it is at send (`attach`). -/
def wireOf (x : WireParts) : Option Wire :=
  match prepare x.1.2 x.2.1 x.2.2 with
  | .ok w => some w
  | .error _ => none

def wireParts (w : Wire) : WireParts := (⟨w.draft.provenance, w.draft.endpoint⟩, w.draft.request, w.draft.credential)

/-- **`prepare` gives back every wire from its parts** — the bound it carries
is what `attach` checks. -/
theorem prepare_parts (w : Wire) : prepare w.draft.endpoint w.draft.request w.draft.credential = .ok w := by
  obtain ⟨⟨p, e, r, c?⟩, hb⟩ := w
  unfold prepare
  split
  · rename_i d hd
    cases c? with
    | none => simp only [attach, Except.ok.injEq] at hd; subst hd; rfl
    | some c =>
      simp only [attach] at hd
      split at hd
      · simp only [Except.ok.injEq] at hd; subst hd; rfl
      · cases hd
  · rename_i x hx
    cases c? with
    | none => simp [attach] at hx
    | some c =>
      simp only [attach] at hx
      split at hx
      · cases hx
      · rename_i hn; exact absurd (hb c rfl) hn

theorem wireOf_parts (w : Wire) : wireOf (wireParts w) = some w := by
  simp only [wireOf, wireParts, prepare_parts]

theorem parts_wireOf {x : WireParts} {w : Wire} (h : wireOf x = some w) : wireParts w = x := by
  obtain ⟨⟨p, e⟩, r, c?⟩ := x
  simp only [wireOf] at h
  split at h
  · rename_i w' hw
    cases h
    have hd := prepare_draft hw
    obtain ⟨d, hb⟩ := w
    cases c? with
    | none => simp only [attach, Except.ok.injEq] at hd; subst hd; rfl
    | some c =>
      simp only [attach] at hd
      split at hd
      · simp only [Except.ok.injEq] at hd; subst hd; rfl
      · cases hd
  · cases h

/-- **A prepared request, re-validated when read.** -/
def wireCodec : Codec Wire :=
  (endpointCodec.prod (requestCodec.prod (Codec.option credentialCodec))).refine wireOf wireParts
    wireOf_parts (fun _ _ h => parts_wireOf h)

/-- A call at its reach: `false` for `safe`, `true` for `any`; a safe call
whose method is not safe refused. -/
def callOf (x : Bool × Wire) : Option Op :=
  if x.1 then some ⟨.any, ⟨x.2, nofun⟩⟩
  else if h : x.2.method.isSafe = true then some ⟨.safe, ⟨x.2, fun _ => h⟩⟩ else none

def callParts (o : Op) : Bool × Wire := (o.1 == .any, o.2.wire)

/-- **The operation: a call, at its reach.** -/
def opCodec : Codec Op :=
  (Codec.bool.prod wireCodec).refine callOf callParts
    (fun ⟨r, c⟩ => by
      cases r with
      | any => rfl
      | safe =>
        show callOf (false, c.wire) = some ⟨.safe, c⟩
        unfold callOf
        simp only [Bool.false_eq_true, ite_false]
        rw [dite_eq_left (c.admitted rfl)])
    (fun x o h => by
      obtain ⟨b, w⟩ := x
      simp only [callOf] at h
      cases b with
      | true => cases h; rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        split at h
        · cases h; rfl
        · cases h)

/-! ## The answer -/

/-- **Why a host has no response to report**, by what a caller does
differently (the rule the outbound clients of this stack share). A Worker's
platform `fetch`
reports every network failure as one `TypeError`, so it answers `failed`
where the native host distinguishes `untrusted`, `forbidden` and `notSent`;
`refused` there is the platform refusing the request it was handed (a header
its `Headers` will not hold). -/
inductive Answer.Class where
  /-- Refused before sending: the request itself is wrong. Fix the caller. -/
  | refused
  /-- The peer's certificate was refused (native only). Never retry. -/
  | untrusted
  /-- The URL resolved to an address the client's policy forbids (native only). -/
  | forbidden
  /-- Nothing was sent, for a reason a later attempt may not meet (native only). -/
  | notSent
  /-- The exchange failed, and the request may have been applied. -/
  | failed
  /-- The bytes were not an HTTP response (native: this client's reader). -/
  | malformed
  deriving DecidableEq, Repr

def Answer.Class.name : Answer.Class → String
  | .refused => "refused" | .untrusted => "untrusted" | .forbidden => "forbidden"
  | .notSent => "notSent" | .failed => "failed" | .malformed => "malformed"

def Answer.Class.ofName? : String → Option Answer.Class
  | "refused" => some .refused | "untrusted" => some .untrusted | "forbidden" => some .forbidden
  | "notSent" => some .notSent | "failed" => some .failed | "malformed" => some .malformed
  | _ => none

/-- **What a host's fetch reports.** A response — its status, its fields in the
order received, its body as read (at most `maxBodyBytes + 1` bytes: one more
than the bound, so that the bound is decided here, not by the host) — or why
there is none. -/
inductive Answer where
  | response (status : Nat) (fields : List (String × String)) (body : ByteArray)
  | failure (cls : Answer.Class) (detail : String)

def classCodec : Codec Answer.Class :=
  Codec.string.refine Answer.Class.ofName? Answer.Class.name (by intro c; cases c <;> rfl)
    (fun s c h => by unfold Answer.Class.ofName? at h; split at h <;> cases h <;> rfl)

def Answer.toSum : Answer → (Nat × List (String × String) × ByteArray) ⊕ (Answer.Class × String)
  | .response s f b => .inl (s, f, b)
  | .failure c d => .inr (c, d)

def Answer.ofSum : (Nat × List (String × String) × ByteArray) ⊕ (Answer.Class × String) → Answer
  | .inl (s, f, b) => .response s f b
  | .inr (c, d) => .failure c d

/-- An answer: `[0, [status, [fields, body]]]` or `[1, [class, detail]]`. -/
def answerCodec : Codec Answer :=
  ((Codec.nat.prod ((Codec.string.prod Codec.string).list.prod Codec.bytes)).sum
    (classCodec.prod Codec.string)).iso Answer.ofSum Answer.toSum
    (by intro x; rcases x with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rfl) (by intro a; cases a <;> rfl)

/-! ## The reply: one classifier, on either host -/

/-- Why a declared fetch has no reply. -/
inductive Failure where
  /-- The host reported no response, of this class. -/
  | host (cls : Answer.Class) (detail : String)
  /-- The body exceeded `maxBodyBytes` — decided here, from what the host read. -/
  | tooLarge (limit : Nat)
  deriving Repr

/-- **The reply to an answer**: `Reply.ofResponse` — the same function
`HttpClient.classify` applies to bytes this client parsed itself — of the
response the host reported. -/
def Answer.reply (w : Wire) : Answer → Except Failure Reply
  | .failure c d => .error (.host c d)
  | .response s f b =>
    match Reply.ofResponse w ⟨s, f.toArray, b⟩ with
    | none => .error (.tooLarge w.draft.request.limits.maxBodyBytes)
    | some r => .ok r

/-- **What the native host reports for an outcome of this client's
transport**: the response its own reader parsed, or the class of its
failure. -/
def Answer.ofOutcome (w : Wire) : Outcome → Answer
  | .refused r => .failure .refused (toString r)
  | .notSent (.certificate f) => .failure .untrusted (toString f)
  | .notSent (.address r) => .failure .forbidden s!"{r.address}: {r.block}"
  | .notSent f => .failure .notSent (toString f)
  | .failed e => .failure .failed (toString e)
  | .received raw =>
    match Http.parseResponseBytes w.draft.request.method raw with
    | .error e => .failure .malformed (toString e)
    | .ok r => .response r.status r.headers.toList r.body

/-- **The declared path replies as the registered one does**: for every
outcome of the native transport, a reply through `Answer.ofOutcome` then
`Answer.reply` is the reply `Outcome.reply` gives — the same response, the
same unfollowed redirect. -/
theorem reply_ofOutcome (w : Wire) (o : Outcome) (r : Reply) :
    (Answer.ofOutcome w o).reply w = .ok r ↔ o.reply w = .ok r := by
  cases o with
  | received raw =>
    cases hp : Http.parseResponseBytes w.draft.request.method raw with
    | error e => simp [Answer.ofOutcome, Outcome.reply, classify, hp, Answer.reply]
    | ok x =>
      have hx : (⟨x.status, x.headers.toList.toArray, x.body⟩ : Http.RawResponse) = x := by
        simp
      simp only [Answer.ofOutcome, Outcome.reply, classify, hp, Answer.reply, hx]
      cases Reply.ofResponse w x <;> simp
  | notSent f => cases f <;> simp [Answer.ofOutcome, Answer.reply, Outcome.reply]
  | _ => simp [Answer.ofOutcome, Answer.reply, Outcome.reply]

/-! ## The primitive and its declaration -/

/-- **Outbound HTTP as a declared primitive**: the registered primitive's
operation and kinds (`HttpClient.primitive`: a call at its reach, `safe` is
`net-observe`), answered by what the host's fetch reports. -/
def fetchPrimitive : Effects.Primitive where
  Op := Op
  Ret _ := Answer
  kind := Op.kind
  inert := Op.inert
  admissible := primitive.admissible
  nonempty _ := ⟨.failure .failed "no answer"⟩

/-- Its wire: the name both hosts find it by, and its codecs. -/
def fetchWire : Effects.Primitive.Wire fetchPrimitive where
  name := "http.fetch"
  op := opCodec
  ret _ := answerCodec

/-- **`http.fetch`, declared.** -/
def declaration : Effects.Declaration := ⟨fetchPrimitive, fetchWire⟩

/-- A safe call is `net-observe`, whatever its value. -/
theorem kind_safe (c : Call .safe) : fetchPrimitive.kind c.op = egress := rfl

/-! ## The laws, stated where a reader looks for them -/

/-- **An endpoint crosses and comes back** (for a URL within CBOR's lengths):
the codec law, which is `Endpoint.parse_url`. -/
theorem endpoint_decode_encode (e : (p : Provenance) × Endpoint p) (h : endpointCodec.Fits e) :
    endpointCodec.decode (endpointCodec.encode e) = some e :=
  Codec.decode_encode _ _ h

/-- **A fetch crosses and comes back**: the operation's codec law, whose
endpoint half is the round trip. -/
theorem op_decode_encode (o : Op) (h : opCodec.Fits o) : opCodec.decode (opCodec.encode o) = some o :=
  Codec.decode_encode _ _ h

/-- **Whatever decodes is an endpoint `parse` produced, under the provenance
it was sent with** — the decoder never builds an endpoint by another rule. -/
theorem endpointOf_parse {x : Provenance × String} {e : (p : Provenance) × Endpoint p}
    (h : endpointOf x = some e) : ∃ he : e.1 = x.1, Endpoint.parse x.1 x.2 = .ok (he ▸ e.2) := by
  obtain ⟨p, s⟩ := x
  simp only [endpointOf] at h
  split at h
  · rename_i e' he'
    split at h
    · cases h; exact ⟨rfl, he'⟩
    · cases h
  · cases h

/-! ### The decoder has teeth: it keeps the provenance -/

/-- How a decoder reads an endpoint from its provenance and URL. -/
abbrev EndpointDecoder := Provenance × String → Option ((p : Provenance) × Endpoint p)

/-- The property: what decodes is what `parse` makes of the URL under the
provenance it was SENT with. -/
def KeepsProvenance (d : EndpointDecoder) : Prop :=
  ∀ x e, d x = some e → e.1 = x.1

theorem endpointOf_keeps : KeepsProvenance endpointOf := fun _ _ h => (endpointOf_parse h).1

/-- **The plausible wrong decoder**: every URL read as an operator's — "the
host only fetches what the app asked for" — so a URL a peer chose,
`http://127.0.0.1:28400/x`, decodes as a plaintext loopback endpoint, which a
peer's URL can never be (`Endpoint.peer_https`). -/
def asOperator : EndpointDecoder := fun x =>
  match Endpoint.parse .operator x.2 with
  | .ok e => some ⟨.operator, e⟩
  | .error _ => none

/-- The canonical loopback URL a peer might send. -/
def peerLoopback : Provenance × String := (.peer, "http://127.0.0.1:28400/x")

set_option maxRecDepth 100000 in
theorem asOperator_peerLoopback : (asOperator peerLoopback).isSome = true := by kernel_decide

/-- **`Formality.Spec`: the endpoint decoder keeps the provenance.** The
counter reads every URL as an operator's, and decodes a peer's loopback URL. -/
def decoderSpec : Formality.Spec EndpointDecoder where
  prop := KeepsProvenance
  impl := endpointOf
  satisfies := endpointOf_keeps
  counter := asOperator
  rejects h := by
    have hs := asOperator_peerLoopback
    revert hs
    cases hd : asOperator peerLoopback with
    | none => simp
    | some e =>
      intro _
      have := h _ _ hd
      have hop : e.1 = .operator := by
        simp only [asOperator] at hd
        split at hd
        · cases hd; rfl
        · cases hd
      rw [hop] at this
      cases this

end Declared

end HttpClient
