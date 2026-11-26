-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Tls
import Check
open Tls

/-!
# `hostcheck` — the host-name check the handshake makes, offline

RFC 9110 §4.3.4: "A reference identity of type CN-ID MUST NOT be used by
clients." OpenSSL falls back to the subject's commonName when a certificate has
no DNS subjectAltName unless `X509_CHECK_FLAG_NEVER_CHECK_SUBJECT` is set, and
until 2026-11-07 `c/tls.c` did not set it (the RFC 9110 triage, gap 6).

The flags live in one macro, `FORMALITY_HOSTFLAGS`, used by the handshake
(`SSL_set_hostflags`) and by `Tls.checkHostRaw` (`X509_check_host`), so this
checks the flags the client actually connects with — offline, against two
fixed certificates. A test, not a theorem: the matching is OpenSSL's.

* `cnOnly`: subject `CN=cn-only.test`, no subjectAltName. Must NOT match
  `cn-only.test`. Before the fix it did (measured: exit 1 with the flag removed).
* `san`: subject `CN=cn-only.test`, `subjectAltName=DNS:san.test`. Must match
  `san.test` (the check is not simply refusing everything) and must not match
  `cn-only.test` (a CN beside a SAN is never consulted, flag or not).

Both generated 2026-11-07 with OpenSSL 3.5.9 (`openssl req -x509 -newkey ec
-pkeyopt ec_paramgen_curve:P-256 -days 36500 -subj …`); the private keys were
discarded — the name check reads only the certificate.

## Why this root is a `module`

So that `main` calls this file's *runtime* initializer, which runs only its
non-`meta` imports'. A legacy (non-`module`) root's initializer
runs every import's legacy initializer, `meta` ones included, so
`KernelDecide`'s compile-time-only `meta import Lean.Elab.…` linked libLean
into this binary although nothing in it runs Lean: 131 MB as a legacy root,
2.7 MB as a module (measured 2026-11-11). The workspace's gate holds every
declared suite to that rule, this executable among them.
-/

def cnOnly : String := "-----BEGIN CERTIFICATE-----
MIIBhDCCASugAwIBAgIUc8jM+eTqSQ8MoD2q0prbsKr/bW4wCgYIKoZIzj0EAwIw
FzEVMBMGA1UEAwwMY24tb25seS50ZXN0MCAXDTI2MTEwNzA3MjE0NVoYDzIxMjYx
MDE0MDcyMTQ1WjAXMRUwEwYDVQQDDAxjbi1vbmx5LnRlc3QwWTATBgcqhkjOPQIB
BggqhkjOPQMBBwNCAASrJ+GRB/2A1ij3GnO34H2hrv+s3floJXhUc04S0QsWSQDB
jTE8B6J3T1fzO4tVtFSCn+3vrhx/uaEF3JgKh7bgo1MwUTAdBgNVHQ4EFgQUQpfD
gS/TRWQyjW3dYHGpxOrRQ+AwHwYDVR0jBBgwFoAUQpfDgS/TRWQyjW3dYHGpxOrR
Q+AwDwYDVR0TAQH/BAUwAwEB/zAKBggqhkjOPQQDAgNHADBEAiBogwgf6ynvDzy1
uUAmqvb3HMMIq4eelmQBRoF20eYwtwIgUXpNEDf7BfI9afClNYTlN71pMUbOrOEi
cou9J+F9srE=
-----END CERTIFICATE-----
"

def san : String := "-----BEGIN CERTIFICATE-----
MIIBmzCCAUCgAwIBAgIUYpL4zQYbL3xY0ZdIHSJnTsZQQq4wCgYIKoZIzj0EAwIw
FzEVMBMGA1UEAwwMY24tb25seS50ZXN0MCAXDTI2MTEwNzA3MjE0NVoYDzIxMjYx
MDE0MDcyMTQ1WjAXMRUwEwYDVQQDDAxjbi1vbmx5LnRlc3QwWTATBgcqhkjOPQIB
BggqhkjOPQMBBwNCAAQdsb+WgUyg48uS5g1SkpFUBLdgcsGKIDly742iMnqcU+LM
jojeORY9XNCdR3bgyY9cZBSBSJaD2TZsKfKjg6gXo2gwZjAdBgNVHQ4EFgQU2BNu
gg/Q7DGlpd+CXH6ENGWBL7gwHwYDVR0jBBgwFoAU2BNugg/Q7DGlpd+CXH6ENGWB
L7gwDwYDVR0TAQH/BAUwAwEB/zATBgNVHREEDDAKgghzYW4udGVzdDAKBggqhkjO
PQQDAgNJADBGAiEAnJNLvMv7rCTroymLRKZAHxOceY1KyXtjTq6u5aMMEJ0CIQDO
qlVRNSZgsUhd6lI1BFCHijSZAxGpe/FL/vRSleYx/A==
-----END CERTIFICATE-----
"

public def main : IO UInt32 := do
  let passed ← IO.mkRef 0
  let failed ← IO.mkRef (#[] : Array String)
  let check (name : String) (got want : UInt8) : IO Unit := do
    if got == want then passed.modify (· + 1); IO.println s!"  ok   {name}"
    else failed.modify (·.push name); IO.println s!"  FAIL {name} (got {got}, want {want})"
  check "a CN-only certificate does not name its CN (RFC 9110 §4.3.4: no CN-ID)"
    (← checkHostRaw cnOnly "cn-only.test") 0
  check "a SAN certificate names its DNS SAN" (← checkHostRaw san "san.test") 1
  check "a SAN certificate does not name its CN" (← checkHostRaw san "cn-only.test") 0
  check "a SAN certificate does not name another host" (← checkHostRaw san "other.test") 0
  check "not a certificate is reported, not matched" (← checkHostRaw "garbage" "san.test") 2
  let fs ← failed.get
  Check.reportCounts "tls hostcheck" (← passed.get) fs.size fs
