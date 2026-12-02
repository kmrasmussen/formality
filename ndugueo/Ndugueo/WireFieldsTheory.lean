-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.WireFields
public import Spec
public meta import Spec
import KernelDecide
public meta import KernelDecide
import all Ndugueo.ResponseFields
import all Ndugueo.Reads
import all Ndugueo.Error
import all Ndugueo.SecurityHeaders
import all Ndugueo.Stream
import all Ndugueo.Route
import all Ndugueo.Status
import all Ndugueo.WireFields
import all Std.Http.Data.Headers.Name
import all Init.Prelude
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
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
import all Init.Data.List.SplitOn.Basic
import all Init.Data.ToString.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString

public section
@[expose] section
open Std.Http

/-!
# `Ndugueo.WireFieldsTheory` — RFC 9110 §5.3 over the fields a response is sent with

The theorems `Ndugueo.WireFields`' docstring lists, in a module of their own
because deciding a field name's lower-case spelling needs `String.toLower`'s
body (`import all`), which the run-time module has no business importing.
-/

namespace Ndugueo

/-! ## Theorems -/

theorem singletonNames_append (a b : List (String × String)) :
    singletonNames (a ++ b) = singletonNames a ++ singletonNames b := by
  simp [singletonNames, List.filter_append]

/-- **RFC 9110 §5.3-3: an admitted response repeats no field name but
`Set-Cookie`.** Over `wireFields`, every field `applyEnvelope` folds. -/
theorem wireFields_distinct (env : Envelope) (body : String)
    (h : env.fieldsRefused body = false) : (singletonNames (env.wireFields body)).Nodup := by
  unfold Envelope.fieldsRefused at h
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h
  exact (Envelope.namesDistinct_iff _).1 h.2

/-- **An admitted envelope's untyped fields go out as written, under
unreserved names.** -/
theorem untyped_sent_as_written (env : Envelope) (body : String)
    (h : env.fieldsRefused body = false) :
    ∀ f ∈ env.headers, isReservedHeader f.1 = false ∧ untypedFieldSendable f = true := by
  unfold Envelope.fieldsRefused at h
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at h
  intro f hf
  have := h.1 f hf
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at this
  exact ⟨by simpa using this.1, by simpa using this.2⟩

/-! ### The framework's channels never collide -/

/-- The names the framework's typed channels can write, in `wireFields`
order. Distinct (`frameworkNames_nodup`). -/
def typedNames : List String :=
  [ cacheControlFieldName.value, accelBufferingFieldName.value, allowFieldName.value
  , locationFieldName, wwwAuthenticateHeader
  , xFrameOptionsFieldName, contentSecurityPolicyFieldName
  , referrerPolicyFieldName, xContentTypeOptionsFieldName
  , contentTypeFieldName.value ]

theorem typedNames_nodup : typedNames.Nodup := by
  kernel_decide

private theorem one_name (n v : String) (hl : n.toLower = n) (hm : mayRepeat n = false) :
    singletonNames [(n, v)] = [n] := by
  simp [singletonNames, hl, hm]

private theorem lower_loc : locationFieldName.toLower = locationFieldName := by kernel_decide
private theorem lower_xfo : xFrameOptionsFieldName.toLower = xFrameOptionsFieldName := by kernel_decide
private theorem lower_csp :
    contentSecurityPolicyFieldName.toLower = contentSecurityPolicyFieldName := by kernel_decide
private theorem lower_rp : referrerPolicyFieldName.toLower = referrerPolicyFieldName := by kernel_decide
private theorem lower_xcto :
    xContentTypeOptionsFieldName.toLower = xContentTypeOptionsFieldName := by kernel_decide
private theorem lower_wa : wwwAuthenticateHeader.toLower = wwwAuthenticateHeader := by kernel_decide
private theorem lower_ct : contentTypeFieldName.value.toLower = contentTypeFieldName.value := by
  kernel_decide
private theorem lower_cc : cacheControlFieldName.value.toLower = cacheControlFieldName.value := by
  kernel_decide
private theorem lower_xab :
    accelBufferingFieldName.value.toLower = accelBufferingFieldName.value := by kernel_decide
private theorem lower_allow : allowFieldName.value.toLower = allowFieldName.value := by
  kernel_decide
private theorem lower_sc : setCookieFieldName.toLower = setCookieFieldName := by kernel_decide

private theorem rep_loc : mayRepeat locationFieldName = false := by kernel_decide
private theorem rep_xfo : mayRepeat xFrameOptionsFieldName = false := by kernel_decide
private theorem rep_csp : mayRepeat contentSecurityPolicyFieldName = false := by kernel_decide
private theorem rep_rp : mayRepeat referrerPolicyFieldName = false := by kernel_decide
private theorem rep_xcto : mayRepeat xContentTypeOptionsFieldName = false := by kernel_decide
private theorem rep_wa : mayRepeat wwwAuthenticateHeader = false := by kernel_decide
private theorem rep_ct : mayRepeat contentTypeFieldName.value = false := by kernel_decide
private theorem rep_cc : mayRepeat cacheControlFieldName.value = false := by kernel_decide
private theorem rep_xab : mayRepeat accelBufferingFieldName.value = false := by kernel_decide
private theorem rep_allow : mayRepeat allowFieldName.value = false := by kernel_decide
private theorem rep_sc : mayRepeat setCookieFieldName = true := by kernel_decide

private theorem cookies_names (cs : List Rfc6265.SetCookie.Checked) :
    singletonNames (cs.map fun c => (setCookieFieldName, c.header)) = [] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons] at ih ⊢
    rw [show (setCookieFieldName, c.header) :: cs.map (fun c => (setCookieFieldName, c.header))
        = [(setCookieFieldName, c.header)] ++ cs.map (fun c => (setCookieFieldName, c.header)) from rfl,
      singletonNames_append, ih]
    simp [singletonNames, lower_sc, rep_sc]

/-- `responseHeaders`' `Location` part, as an `Option.toList`. -/
def locPart (env : Envelope) : List (String × String) :=
  (env.location.map fun l => (locationFieldName, l)).toList

theorem responseHeaders_split (env : Envelope) :
    responseHeaders env = locPart env ++ safeHeaders env.headers
      ++ env.cookies.map (fun c => (setCookieFieldName, c.header)) ++ env.challengeHeaders
      ++ env.securityHeaders := by
  unfold responseHeaders Envelope.otherHeaders locPart
  cases env.location <;> rfl

/-- The names of an envelope's security headers: the four, in order, the
referrer's when it sets one. -/
theorem securityHeaders_names (env : Envelope) :
    List.Sublist (singletonNames env.securityHeaders)
      [ xFrameOptionsFieldName, contentSecurityPolicyFieldName, referrerPolicyFieldName
      , xContentTypeOptionsFieldName ] := by
  unfold Envelope.securityHeaders ResponseSecurity.lines
  cases env.security.referrer with
  | none =>
    simp [singletonNames, lower_xfo, lower_csp, lower_xcto, rep_xfo, rep_csp, rep_xcto]
  | some r =>
    simp [singletonNames, lower_xfo, lower_csp, lower_rp, lower_xcto, rep_xfo, rep_csp, rep_rp,
      rep_xcto]

/-- The names of `responseHeaders` of an envelope with no untyped field: a
sublist of the location, `WWW-Authenticate` and the security headers. -/
private theorem responseHeaders_names (env : Envelope) (h : env.headers = []) :
    List.Sublist (singletonNames (responseHeaders env))
      [ locationFieldName, wwwAuthenticateHeader
      , xFrameOptionsFieldName, contentSecurityPolicyFieldName
      , referrerPolicyFieldName, xContentTypeOptionsFieldName ] := by
  have hloc : List.Sublist (singletonNames (locPart env)) [locationFieldName] := by
    unfold locPart
    cases env.location with
    | none => simp [singletonNames]
    | some l => simp [singletonNames, lower_loc, rep_loc]
  have hsec := securityHeaders_names env
  have hch : List.Sublist (singletonNames env.challengeHeaders) [wwwAuthenticateHeader] := by
    unfold Envelope.challengeHeaders
    split
    · simp [singletonNames]
    · rw [one_name _ _ lower_wa rep_wa]; exact List.Sublist.refl _
  have hrest : singletonNames (safeHeaders env.headers ++
      env.cookies.map (fun c => (setCookieFieldName, c.header))) = [] := by
    rw [singletonNames_append, h, cookies_names]; rfl
  have key := hloc.append (hch.append hsec)
  rw [responseHeaders_split, List.append_assoc, List.append_assoc, List.append_assoc,
    singletonNames_append, ← List.append_assoc (safeHeaders _), singletonNames_append,
    hrest, List.nil_append, singletonNames_append]
  exact key

/-- The names of `typedFields`: a sublist of caching, buffering and `Allow`. -/
private theorem typedFields_names (env : Envelope) (plan : BodyPlan) :
    List.Sublist (singletonNames (env.typedFields plan))
      [ cacheControlFieldName.value, accelBufferingFieldName.value, allowFieldName.value ] := by
  unfold Envelope.typedFields Envelope.cacheControlFields
  cases hc : env.cacheControl <;> cases hp : plan.isStream <;> cases ha : env.allow <;>
    simp [singletonNames, lower_cc, lower_xab, lower_allow, rep_cc, rep_xab, rep_allow]

/-- The `Content-Type` line's name. -/
theorem contentTypeField_names (plan : BodyPlan) :
    singletonNames [contentTypeField plan] = [contentTypeFieldName.value] := by
  simp [singletonNames, contentTypeField, lower_ct, rep_ct]

/-- **The framework's channels never collide.** An envelope that writes no
untyped field is never refused, whatever its location, security policy,
challenges, cookies, caching, `Allow` and body — so the `500` of
`fieldsRefused` is reached only through `Envelope.headers`. -/
theorem typedFields_never_refused (env : Envelope) (body : String) (h : env.headers = []) :
    env.fieldsRefused body = false := by
  unfold Envelope.fieldsRefused
  rw [h]
  simp only [List.any_nil, Bool.false_or, Bool.not_eq_false']
  rw [Envelope.namesDistinct_iff]
  unfold Envelope.wireFields
  rw [singletonNames_append, singletonNames_append, contentTypeField_names]
  have hsub := ((typedFields_names env (env.bodyPlan body)).append (responseHeaders_names env h)).append
    (List.Sublist.refl [contentTypeFieldName.value])
  exact typedNames_nodup.sublist (by simpa [typedNames] using hsub)

/-! ### Exactly one `Content-Type` -/

/-- Is this the `Content-Type` field? Case-insensitive. -/
def isContentType (f : String × String) : Bool := f.1.toLower == contentTypeFieldName.value

private theorem frameworkField_ct (n : String) (h : (n.toLower == contentTypeFieldName.value) = true) :
    isReservedHeader n = true := by
  have hn : n.toLower = contentTypeFieldName.value := by simpa using h
  have hf : frameworkFieldNames.contains contentTypeFieldName.value = true := by kernel_decide
  unfold isReservedHeader isFrameworkField
  rw [hn, hf]
  simp

private theorem safeHeaders_no_ct (hs : List (String × String)) :
    (safeHeaders hs).filter isContentType = [] := by
  unfold safeHeaders
  rw [List.filter_filter, List.filter_eq_nil_iff]
  intro ⟨n, v⟩ _
  by_cases hc : (n.toLower == contentTypeFieldName.value) = true
  · simp [frameworkField_ct n hc]
  · simp [isContentType, hc]

private theorem not_ct (n : String) (hl : n.toLower = n) (hne : (n == contentTypeFieldName.value) = false)
    (v : String) : isContentType (n, v) = false := by
  simp [isContentType, hl, hne]

private theorem ne_ct_loc : (locationFieldName == contentTypeFieldName.value) = false := by kernel_decide
private theorem ne_ct_xfo : (xFrameOptionsFieldName == contentTypeFieldName.value) = false := by
  kernel_decide
private theorem ne_ct_csp : (contentSecurityPolicyFieldName == contentTypeFieldName.value) = false := by
  kernel_decide
private theorem ne_ct_rp : (referrerPolicyFieldName == contentTypeFieldName.value) = false := by
  kernel_decide
private theorem ne_ct_xcto : (xContentTypeOptionsFieldName == contentTypeFieldName.value) = false := by
  kernel_decide
private theorem ne_ct_wa : (wwwAuthenticateHeader == contentTypeFieldName.value) = false := by
  kernel_decide
private theorem ne_ct_sc : (setCookieFieldName == contentTypeFieldName.value) = false := by
  kernel_decide
private theorem ne_ct_cc : (cacheControlFieldName.value == contentTypeFieldName.value) = false := by
  kernel_decide
private theorem ne_ct_xab : (accelBufferingFieldName.value == contentTypeFieldName.value) = false := by
  kernel_decide
private theorem ne_ct_allow : (allowFieldName.value == contentTypeFieldName.value) = false := by
  kernel_decide

private theorem loc_no_ct (env : Envelope) : (locPart env).filter isContentType = [] := by
  unfold locPart
  cases env.location <;> simp [isContentType, lower_loc, ne_ct_loc]

/-- No security line is a `Content-Type`, whatever the policy. -/
theorem securityLines_no_ct (s : ResponseSecurity) : s.lines.filter isContentType = [] := by
  apply ResponseSecurity.filter_lines
  intro n hn v
  simp only [securityFieldNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact not_ct _ lower_xfo ne_ct_xfo v
  · exact not_ct _ lower_csp ne_ct_csp v
  · exact not_ct _ lower_rp ne_ct_rp v
  · exact not_ct _ lower_xcto ne_ct_xcto v

private theorem security_no_ct (env : Envelope) : env.securityHeaders.filter isContentType = [] :=
  securityLines_no_ct _

private theorem challenge_no_ct (env : Envelope) : env.challengeHeaders.filter isContentType = [] := by
  unfold Envelope.challengeHeaders
  split <;> simp [isContentType, lower_wa, ne_ct_wa]

private theorem cookies_no_ct (env : Envelope) :
    (env.cookies.map fun c => (setCookieFieldName, c.header)).filter isContentType = [] := by
  rw [List.filter_eq_nil_iff]
  intro f hf
  simp only [List.mem_map] at hf
  obtain ⟨c, _, rfl⟩ := hf
  simp [not_ct _ lower_sc ne_ct_sc]

private theorem typedFields_no_ct (env : Envelope) (plan : BodyPlan) :
    (env.typedFields plan).filter isContentType = [] := by
  unfold Envelope.typedFields Envelope.cacheControlFields
  cases env.cacheControl <;> cases plan.isStream <;> cases env.allow <;>
    simp [isContentType, lower_cc, lower_xab, lower_allow, ne_ct_cc, ne_ct_xab, ne_ct_allow]

theorem contentTypeField_ct (plan : BodyPlan) :
    [contentTypeField plan].filter isContentType = [contentTypeField plan] := by
  simp [isContentType, contentTypeField, lower_ct]

/-- **Every response carries exactly one `Content-Type`**, the planned
body's — for every envelope, refused or not: the untyped channel cannot add a
second (`content-type` is framework-owned, so `safeHeaders` drops it and
`fieldsRefused` refuses the envelope), and no typed channel writes one. -/
theorem wireFields_one_contentType (env : Envelope) (body : String) :
    (env.wireFields body).filter isContentType
      = [(contentTypeFieldName.value, (env.bodyPlan body).mediaType.render)] := by
  unfold Envelope.wireFields
  rw [responseHeaders_split]
  simp only [List.filter_append, loc_no_ct, security_no_ct, safeHeaders_no_ct, cookies_no_ct,
    challenge_no_ct, typedFields_no_ct, contentTypeField_ct, List.nil_append]
  rfl

/-! ### Spot checks on the reserved names

Kernel-reduced (`kernel_decide`), not `native_decide`: with `String.toLower`'s
body imported (`import all`), the kernel evaluates these literals, so they rest
on no compiler. -/

/-- **The literal spellings are `Std.Http`'s names** — `stdHttpFieldNames` is
spelled out (see `Ndugueo.ResponseFields` for why), and this keeps it equal to
the constants `Std.Http` itself erases, inserts and tests with. -/
theorem stdHttpFieldNames_spelling :
    stdHttpFieldNames = [ Header.Name.contentLength, Header.Name.transferEncoding
      , Header.Name.connection, Header.Name.keepAlive, Header.Name.server ].map (·.value) ∧
    dateFieldName = Header.Name.date.value ∧
    contentTypeFieldName.value = Header.Name.contentType.value := by
  kernel_decide

/-- **The framework-owned fields are reserved**, in any case
(`CONTENT-TYPE` by `toUpper`; the names are `Std.Http`'s constants, so the
stringly-typed ratchet has nothing to count). -/
theorem reservedHeader_framework :
    isReservedHeader "server-timing" = true ∧ isReservedHeader "Server-Timing" = true ∧
    isReservedHeader contentTypeFieldName.value = true ∧
    isReservedHeader contentTypeFieldName.value.toUpper = true ∧
    isReservedHeader "content-length" = true ∧ isReservedHeader "transfer-encoding" = true ∧
    isReservedHeader "connection" = true ∧ isReservedHeader "keep-alive" = true ∧
    isReservedHeader "date" = true ∧ isReservedHeader "Server" = true ∧
    isReservedHeader "x-accel-buffering" = true := by
  kernel_decide

/-- **And so are the typed fields' names**, in any case: `Cache-Control` and
`Allow` each have one source, the envelope's typed field
(`wireFields_cacheControl`, `wireFields_allow`). Until 2026-11-10 this theorem
was `reservedHeader_typed_not_yet`, stating the opposite: four packages wrote
them through the untyped channel, and reserving them would have refused those
responses at run time. All four moved first, then this was inverted. -/
theorem reservedHeader_typed :
    isReservedHeader "cache-control" = true ∧ isReservedHeader "Cache-Control" = true ∧
    isReservedHeader cacheControlFieldName.value = true ∧
    isReservedHeader "allow" = true ∧ isReservedHeader "Allow" = true ∧
    isReservedHeader allowFieldName.value = true := by
  kernel_decide

/-- **The trim bypass, the half the kernel can state.** `" set-cookie"` is not
a reserved spelling: `isReservedHeader` lower-cases, it does not trim. The
other half — `Std.Http` trims it to `set-cookie`, so `untypedFieldSendable`
refuses it and the envelope is answered `500` — is checked on the wire by
`statustest`, not here: the kernel does not reduce `Header.Name.ofString?`
(its `String.trimAscii` goes through `String.Slice`, whose search is not
reducible even with the bodies imported; tried 2026-11-10). Until 2026-11-10
such a field went out as a forged `Set-Cookie`. -/
theorem trimmed_setCookie_unreserved : isReservedHeader " set-cookie" = false := by
  kernel_decide

/-- **The trim bypass, closed — the whole of it, in the kernel.** `" set-cookie"`
is not sent as written (its lower-case spelling is not a token), so an envelope
carrying it is refused (`fieldsRefused`), and the fold, which sends exactly
`exactField?`'s field, could not have sent it as `set-cookie` anyway. Until
2026-11-10 this half was `statustest`'s alone: the check went through
`Header.Name.ofString?`, whose trim the kernel does not reduce. -/
theorem untypedFieldSendable_trimmed :
    untypedFieldSendable (" set-cookie", "sid=evil") = false ∧
    exactField? (" set-cookie", "sid=evil") = none ∧
    untypedFieldSendable (setCookieFieldName ++ " ", "sid=evil") = false ∧
    untypedFieldSendable ("x-a", " padded") = false ∧
    untypedFieldSendable ("X-Request-Id", "abc") = true := by
  kernel_decide

/-! ### No field `Std.Http` owns -/

private theorem later_framework (n : String) (h : laterFieldNames.contains n = true) :
    frameworkFieldNames.contains n = true := by
  unfold frameworkFieldNames
  simp only [List.contains_iff_mem, List.mem_append] at h ⊢
  exact Or.inr h


/-- A field the untyped channel lets through is not reserved. -/
theorem unreserved_of_safe {hs : List (String × String)} {f : String × String}
    (hf : f ∈ safeHeaders hs) : isReservedHeader f.1 = false := by
  unfold safeHeaders at hf
  simpa using (List.mem_filter.1 hf).2

/-- **The names the framework writes itself**: every line of a routed response
that does not come from the untyped channel has one of these names —
`Location`, the security headers, `Set-Cookie`, `WWW-Authenticate`, the typed
fields, `Content-Type`. -/
def fixedLineNames : List String :=
  [ locationFieldName, xFrameOptionsFieldName, contentSecurityPolicyFieldName
  , referrerPolicyFieldName, xContentTypeOptionsFieldName, setCookieFieldName, wwwAuthenticateHeader
  , cacheControlFieldName.value, accelBufferingFieldName.value, allowFieldName.value
  , contentTypeFieldName.value ]

/-- **Where every field of a routed response comes from**: the untyped channel,
past its filter, or one of the framework's own names. The one case split every
"no field named …" theorem below is an instance of. -/
theorem wireFields_names (env : Envelope) (body : String) :
    ∀ f ∈ env.wireFields body, f ∈ safeHeaders env.headers ∨ f.1 ∈ fixedLineNames := by
  intro f hf
  unfold Envelope.wireFields at hf
  rw [responseHeaders_split] at hf
  simp only [List.mem_append, List.mem_singleton] at hf
  rcases hf with (ht | ((((hl | hh) | hc) | hw) | hs)) | hct
  · unfold Envelope.typedFields Envelope.cacheControlFields at ht
    simp only [List.mem_append] at ht
    rcases ht with (h2 | h3) | h4
    · split at h2 <;> simp at h2 <;> subst h2 <;> exact .inr (by simp [fixedLineNames])
    · split at h3 <;> simp at h3; subst h3; exact .inr (by simp [fixedLineNames])
    · cases h : env.allow <;> simp [h] at h4; subst h4; exact .inr (by simp [fixedLineNames])
  · unfold locPart at hl
    cases h : env.location <;> simp [h] at hl
    subst hl; exact .inr (by simp [fixedLineNames])
  · exact .inl hh
  · simp only [List.mem_map] at hc
    obtain ⟨c, _, rfl⟩ := hc
    exact .inr (by simp [fixedLineNames])
  · unfold Envelope.challengeHeaders at hw
    split at hw
    · simp at hw
    · simp at hw; subst hw; exact .inr (by simp [fixedLineNames])
  · have := env.security.lines_names f hs
    simp only [securityFieldNames, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h <;> rw [h] <;> exact .inr (by simp [fixedLineNames])
  · subst hct; unfold contentTypeField; exact .inr (by simp [fixedLineNames])

/-- **A routed response's fields name no security header**: the typed fields,
`Location`, the untyped channel past its filter (all four names are reserved),
`Set-Cookie` and `WWW-Authenticate`. So its security headers are its
`security`'s alone (`WireResponse.Disciplined.securityOnce`). -/
theorem Envelope.fields_noSecurity (env : Envelope) (body : String) :
    ∀ f ∈ env.typedFields (env.bodyPlan body) ++ env.otherHeaders,
      securityFieldNames.contains f.1.toLower = false := by
  intro f hf
  unfold Envelope.otherHeaders at hf
  simp only [List.mem_append] at hf
  rcases hf with ht | (((hl | hh) | hc) | hw)
  · unfold Envelope.typedFields Envelope.cacheControlFields at ht
    simp only [List.mem_append] at ht
    rcases ht with (h2 | h3) | h4
    · split at h2 <;> simp at h2 <;> subst h2 <;> (dsimp only; kernel_decide)
    · split at h3 <;> simp at h3; subst h3; dsimp only; kernel_decide
    · cases h : env.allow <;> simp [h] at h4; subst h4; dsimp only; kernel_decide
  · cases h : env.location <;> simp [h] at hl
    subst hl; dsimp only; kernel_decide
  · have hu := unreserved_of_safe hh
    cases hc : securityFieldNames.contains f.1.toLower
    · rfl
    · exfalso
      have hm : f.1.toLower ∈ securityFieldNames := by simpa using hc
      have : reservedHeaderNames.contains f.1.toLower = true := by
        simp only [securityFieldNames, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h <;> rw [h] <;> kernel_decide
      unfold isReservedHeader at hu
      rw [this] at hu
      simp at hu
  · simp only [List.mem_map] at hc
    obtain ⟨c, _, rfl⟩ := hc
    dsimp only; kernel_decide
  · unfold Envelope.challengeHeaders at hw
    split at hw
    · simp at hw
    · simp at hw; subst hw; dsimp only; kernel_decide

/-- **A set of names no routed response carries**, for every envelope: any `S`
whose names are all reserved from the untyped channel and none of which the
framework writes itself. -/
theorem wireFields_avoid (S : List String)
    (hres : ∀ n : String, S.contains n.toLower = true → isReservedHeader n = true)
    (hfix : ∀ n ∈ fixedLineNames, S.contains n.toLower = false)
    (env : Envelope) (body : String) :
    ∀ f ∈ env.wireFields body, S.contains f.1.toLower = false := by
  intro f hf
  rcases wireFields_names env body f hf with hs | hx
  · cases hc : S.contains f.1.toLower
    · rfl
    · have := hres _ hc
      rw [unreserved_of_safe hs] at this
      cases this
  · exact hfix _ hx

private theorem later_reserved (n : String) (h : laterFieldNames.contains n.toLower = true) :
    isReservedHeader n = true := by
  have := later_framework _ h
  unfold isReservedHeader isFrameworkField
  rw [this]
  simp

private theorem fixed_not_later : ∀ n ∈ fixedLineNames, laterFieldNames.contains n.toLower = false := by
  kernel_decide

/-- **Ndugueo writes none of the fields a later layer writes**, for every
envelope: not the framing, not `Connection` or `Keep-Alive`, not `Server`
(`Std.Http`'s), and not `Server-Timing` (the observer's, reserved
2026-11-10). So `Std.Http`'s insert-if-absent of `Server` always inserts, its
erase-then-set of the framing and `Connection` leaves one of each — read in
v4.35.0's source, not proved — and the observer's `Server-Timing` is the only
one. `Date` is not in the envelope either (`wireFields_no_date`): the
dispatcher adds it (`routedResponse`, since 2026-11-11). -/
theorem wireFields_no_later (env : Envelope) (body : String) :
    ∀ f ∈ env.wireFields body, laterFieldNames.contains f.1.toLower = false :=
  wireFields_avoid laterFieldNames later_reserved fixed_not_later env body

private theorem otherRole_reserved (n : String) (h : otherRoleFieldNames.contains n.toLower = true) :
    isReservedHeader n = true := by
  unfold isReservedHeader isOtherRoleField
  rw [h]
  simp

private theorem fixed_not_otherRole :
    ∀ n ∈ fixedLineNames, otherRoleFieldNames.contains n.toLower = false := by
  kernel_decide

/-- **rfc9110-2.2-3, server side: a routed response carries no field of
another role** — no request field (`Host`, `Authorization`, `Cookie`, the
preconditions, `Range`, …) and no intermediary's (`Via`, `Age`, a proxy's
challenge), for every envelope and body. The untyped channel cannot pass one
(`isOtherRoleField` is reserved) and the framework writes none. Fails with
`isOtherRoleField` removed from `isReservedHeader` (mutation W1). -/
theorem wireFields_no_otherRole (env : Envelope) (body : String) :
    ∀ f ∈ env.wireFields body, otherRoleFieldNames.contains f.1.toLower = false :=
  wireFields_avoid otherRoleFieldNames otherRole_reserved fixed_not_otherRole env body

/-- `Std.Http`'s fields in particular (`wireFields_no_later`). -/
theorem wireFields_no_stdHttp (env : Envelope) (body : String) :
    ∀ f ∈ env.wireFields body, stdHttpFieldNames.contains f.1.toLower = false := by
  intro f hf
  have h := wireFields_no_later env body f hf
  unfold laterFieldNames at h
  simp only [List.contains_append, Bool.or_eq_false_iff] at h
  exact h.1.1

private theorem dispatcher_framework (n : String) (h : dispatcherFieldNames.contains n = true) :
    frameworkFieldNames.contains n = true := by
  unfold frameworkFieldNames
  simp only [List.contains_iff_mem, List.mem_append] at h ⊢
  exact Or.inl (Or.inr h)

private theorem dispatcher_reserved (n : String) (h : dispatcherFieldNames.contains n.toLower = true) :
    isReservedHeader n = true := by
  have := dispatcher_framework _ h
  unfold isReservedHeader isFrameworkField
  rw [this]
  simp

private theorem fixed_not_dispatcher :
    ∀ n ∈ fixedLineNames, dispatcherFieldNames.contains n.toLower = false := by
  kernel_decide

/-- **No envelope's fields carry `Date`**: the untyped channel cannot (it is
reserved) and the framework writes none in the envelope — the dispatcher adds
the one `Date` after (`Ndugueo.ResponseDate.routedResponse`). -/
theorem wireFields_no_date (env : Envelope) (body : String) :
    ∀ f ∈ env.wireFields body, dispatcherFieldNames.contains f.1.toLower = false :=
  wireFields_avoid dispatcherFieldNames dispatcher_reserved fixed_not_dispatcher env body

/-! ### `Cache-Control` and `Allow`: one source each

Reserved 2026-11-10 (`reservedHeader_typed`). What the reservation buys is the
pair of statements below: the lines of a routed response named
`Cache-Control` are **exactly** the envelope's typed policy (or a stream's
default), and those named `Allow` are exactly its typed methods — for every
envelope, whatever its untyped `headers` hold, refused or not. Before the
reservation the most that could be said was "at most one, else refused"
(`wireFields_distinct`), which is about the refusal, not the field. -/

/-- The lines named `n` (lower-case), compared case-insensitively. -/
def linesNamed (n : String) (fs : List (String × String)) : List (String × String) :=
  fs.filter (·.1.toLower == n)

private theorem linesNamed_safeHeaders {n : String} (hn : reservedHeaderNames.contains n = true)
    (hs : List (String × String)) : linesNamed n (safeHeaders hs) = [] := by
  unfold linesNamed safeHeaders
  rw [List.filter_filter, List.filter_eq_nil_iff]
  intro ⟨m, v⟩ _
  by_cases h : m.toLower = n
  · have hr : isReservedHeader m = true := by
      unfold isReservedHeader; rw [h, hn]; rfl
    simp [hr]
  · simp [h]

/-- **The security headers carry no line under a name none of the four is.** -/
theorem filter_named_security (env : Envelope) {n : String}
    (h : ∀ m ∈ securityFieldNames, (m.toLower == n) = false) :
    env.securityHeaders.filter (fun x => x.fst.toLower == n) = [] :=
  env.security.filter_lines fun m hm _ => h m hm

/-- `securityFieldNames` against one name, decided name by name. -/
theorem securityFieldNames_ne {n : String}
    (hx : (xFrameOptionsFieldName.toLower == n) = false)
    (hc : (contentSecurityPolicyFieldName.toLower == n) = false)
    (hr : (referrerPolicyFieldName.toLower == n) = false)
    (ht : (xContentTypeOptionsFieldName.toLower == n) = false) :
    ∀ m ∈ securityFieldNames, (m.toLower == n) = false := by
  intro m hm
  simp only [securityFieldNames, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> assumption

/-- **`responseHeaders` names no typed field**: every part of it is a fixed
other name, or the untyped channel, which a reserved name cannot pass. -/
private theorem linesNamed_responseHeaders (env : Envelope) {n : String}
    (hn : n = cacheControlFieldName.value ∨ n = allowFieldName.value) :
    linesNamed n (responseHeaders env) = [] := by
  have hres : reservedHeaderNames.contains n = true := by
    rcases hn with rfl | rfl <;> kernel_decide
  have hloc : (locationFieldName.toLower == n) = false := by
    rcases hn with rfl | rfl <;> kernel_decide
  have hxfo : (xFrameOptionsFieldName.toLower == n) = false := by
    rcases hn with rfl | rfl <;> kernel_decide
  have hcsp : (contentSecurityPolicyFieldName.toLower == n) = false := by
    rcases hn with rfl | rfl <;> kernel_decide
  have hrp : (referrerPolicyFieldName.toLower == n) = false := by
    rcases hn with rfl | rfl <;> kernel_decide
  have hsc : (setCookieFieldName.toLower == n) = false := by
    rcases hn with rfl | rfl <;> kernel_decide
  have hwa : (wwwAuthenticateHeader.toLower == n) = false := by
    rcases hn with rfl | rfl <;> kernel_decide
  have hxcto : (xContentTypeOptionsFieldName.toLower == n) = false := by
    rcases hn with rfl | rfl <;> kernel_decide
  have hsafe := linesNamed_safeHeaders hres env.headers
  rw [responseHeaders_split]
  unfold linesNamed at *
  simp only [List.filter_append]
  rw [hsafe, filter_named_security env (securityFieldNames_ne hxfo hcsp hrp hxcto)]
  unfold locPart Envelope.challengeHeaders
  cases env.location <;> split <;>
    simp [List.filter_map, Function.comp_def, hloc, hsc, hwa]

private theorem ct_ne_cc : (contentTypeFieldName.value.toLower == cacheControlFieldName.value) = false := by
  kernel_decide
private theorem ct_ne_allow : (contentTypeFieldName.value.toLower == allowFieldName.value) = false := by
  kernel_decide
private theorem xab_ne_cc : (accelBufferingFieldName.value.toLower == cacheControlFieldName.value) = false := by
  kernel_decide
private theorem xab_ne_allow : (accelBufferingFieldName.value.toLower == allowFieldName.value) = false := by
  kernel_decide
private theorem allow_ne_cc : (allowFieldName.value.toLower == cacheControlFieldName.value) = false := by
  kernel_decide
private theorem cc_ne_allow : (cacheControlFieldName.value.toLower == allowFieldName.value) = false := by
  kernel_decide

/-- **Every `Cache-Control` line of a routed response is the envelope's typed
policy** — or, with none stated, a stream's `no-cache` — for every envelope
and body, whatever `headers` holds. One source, so "this response is
`no-store`" (RFC 6749 §5.1, RFC 9111 §5.2.2.5) is a fact about
`Envelope.cacheControl` alone. Fails if `cache-control` leaves
`reservedHeaderNames` (mutation R1). -/
theorem wireFields_cacheControl (env : Envelope) (body : String) :
    linesNamed cacheControlFieldName.value (env.wireFields body)
      = env.cacheControlFields (env.bodyPlan body) := by
  have hr := linesNamed_responseHeaders env (.inl rfl)
  unfold Envelope.wireFields
  unfold linesNamed at hr ⊢
  rw [List.filter_append, List.filter_append, hr]
  unfold Envelope.typedFields Envelope.cacheControlFields contentTypeField
  cases env.cacheControl <;> cases (env.bodyPlan body).isStream <;> cases env.allow <;>
    simp [lower_cc, ct_ne_cc, xab_ne_cc, allow_ne_cc]

/-- **Every `Allow` line of a routed response is the envelope's typed
methods**, for every envelope and body, whatever `headers` holds — so a `405`
(RFC 9110 §15.5.6) lists what `Envelope.allow` says and nothing a handler
spelled. Fails if `allow` leaves `reservedHeaderNames` (mutation R2). -/
theorem wireFields_allow (env : Envelope) (body : String) :
    linesNamed allowFieldName.value (env.wireFields body)
      = (env.allow.map fun ms => (allowFieldName.value, allowValue ms)).toList := by
  have hr := linesNamed_responseHeaders env (.inr rfl)
  unfold Envelope.wireFields
  unfold linesNamed at hr ⊢
  rw [List.filter_append, List.filter_append, hr]
  unfold Envelope.typedFields Envelope.cacheControlFields contentTypeField
  cases env.cacheControl <;> cases (env.bodyPlan body).isStream <;> cases env.allow <;>
    simp [lower_allow, ct_ne_allow, xab_ne_allow, cc_ne_allow]

/-! ### `Location`: one source -/

private theorem loc_reserved : reservedHeaderNames.contains locationFieldName = true := by
  kernel_decide
private theorem xfo_ne_loc : (xFrameOptionsFieldName.toLower == locationFieldName) = false := by
  kernel_decide
private theorem csp_ne_loc : (contentSecurityPolicyFieldName.toLower == locationFieldName) = false := by
  kernel_decide
private theorem rp_ne_loc : (referrerPolicyFieldName.toLower == locationFieldName) = false := by
  kernel_decide
private theorem xcto_ne_loc : (xContentTypeOptionsFieldName.toLower == locationFieldName) = false := by
  kernel_decide
private theorem sc_ne_loc : (setCookieFieldName.toLower == locationFieldName) = false := by
  kernel_decide
private theorem wa_ne_loc : (wwwAuthenticateHeader.toLower == locationFieldName) = false := by
  kernel_decide
private theorem cc_ne_loc : (cacheControlFieldName.value.toLower == locationFieldName) = false := by
  kernel_decide
private theorem xab_ne_loc : (accelBufferingFieldName.value.toLower == locationFieldName) = false := by
  kernel_decide
private theorem allow_ne_loc : (allowFieldName.value.toLower == locationFieldName) = false := by
  kernel_decide
private theorem ct_ne_loc : (contentTypeFieldName.value.toLower == locationFieldName) = false := by
  kernel_decide

/-- **Every `Location` line of a routed response is the envelope's
`location`**, for every envelope and body, whatever `headers` holds:
`location` is reserved from the untyped channel, and the framework writes the
name once, from `Envelope.location`. So a check of `Envelope.location` is a
check of every `Location` the response carries (`Envelope.locationRefused`). -/
theorem wireFields_location (env : Envelope) (body : String) :
    linesNamed locationFieldName (env.wireFields body) = locPart env := by
  have hsafe := linesNamed_safeHeaders loc_reserved env.headers
  unfold Envelope.wireFields
  rw [responseHeaders_split]
  unfold linesNamed at *
  simp only [List.filter_append]
  rw [hsafe, filter_named_security env (securityFieldNames_ne xfo_ne_loc csp_ne_loc rp_ne_loc xcto_ne_loc)]
  unfold locPart Envelope.challengeHeaders Envelope.typedFields
    Envelope.cacheControlFields contentTypeField
  cases env.location <;> cases env.cacheControl <;>
    cases (env.bodyPlan body).isStream <;> cases env.allow <;> cases env.challenges.isEmpty <;>
    simp [List.filter_map, Function.comp_def, lower_loc,
      sc_ne_loc, wa_ne_loc, cc_ne_loc, xab_ne_loc, allow_ne_loc, ct_ne_loc]

/-! ## Teeth: the append-only merge -/

/-- The untyped-channel filter as it was until 2026-11-10: the names with a
typed channel, CORS and the validators — but not the framework's own fields,
so `Content-Type` passed. -/
def appendOnlySafeHeaders (hs : List (String × String)) : List (String × String) :=
  hs.filter fun (n, _) =>
    !(reservedHeaderNames.contains n.toLower || isCorsHeader n || isValidatorHeader n)

/-- **What reached the wire until 2026-11-10**: `responseHeaders` with the old
filter, then the content type `Std.Http`'s body builder appended — after, not
instead of, whatever the route wrote. Never refused. -/
def appendOnlyFields (env : Envelope) (body : String) : Option (List (String × String)) :=
  some ((match env.location with
          | some loc => [(locationFieldName, loc)]
          | none => [])
        ++ env.securityHeaders
        ++ appendOnlySafeHeaders env.headers
        ++ env.cookies.map (fun c => (setCookieFieldName, c.header))
        ++ env.challengeHeaders
        ++ [(contentTypeFieldName.value, (env.bodyPlan body).mediaType.render)])

/-- **What `applyEnvelope` sends now**: the fields, or nothing (a `500`). -/
def sentFields (env : Envelope) (body : String) : Option (List (String × String)) :=
  if env.fieldsRefused body then none else some (env.wireFields body)

/-- The property, over implementations of "the fields a response is sent
with, or a refusal": every response sent repeats no name but `Set-Cookie`,
and a response that uses only typed channels is sent. The second half rules
out the implementation that refuses everything. -/
def DistinctFieldNames (f : Envelope → String → Option (List (String × String))) : Prop :=
  (∀ env body fs, f env body = some fs → (singletonNames fs).Nodup)
  ∧ (∀ env body, env.headers = [] → (f env body).isSome)

/-- **RFC 9110 §5.3-3 has teeth.** The counter is the merge this framework
had until 2026-11-10: a route's `Content-Type` sent beside the framework's. -/
def fieldsSpec : Formality.Spec (Envelope → String → Option (List (String × String))) where
  prop := DistinctFieldNames
  impl := sentFields
  satisfies := by
    refine ⟨fun env body fs h => ?_, fun env body h => ?_⟩
    · unfold sentFields at h
      split at h
      · cases h
      · rename_i hr
        cases h
        exact wireFields_distinct env body (by simpa using hr)
    · simp [sentFields, typedFields_never_refused env body h]
  counter := appendOnlyFields
  rejects := fun h => by
    have := h.1 { headers := [(contentTypeFieldName.value, Rfc9110.MediaType.html.render)] } "null" _ rfl
    revert this
    kernel_decide

end Ndugueo
