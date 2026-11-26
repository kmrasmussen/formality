#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-jose-openssl's hand mutations, repeatable: the
# native half's (the header-jwk verifier, the native evaluator and the
# specification it instantiates); formality-jose's table holds the pure half's.
#
# Each mutation is a plausible wrong implementation; each must BREAK the build
# of the `JoseOpenssl` library, where the theorems that rule it out are stated.
# Run under a memory cap. The driver, its exit codes (0 / 1 survived / 2 stale /
# 3 duplicate label) and `retire` are formality-core/tool/mutation-driver.sh's;
# the gate runs `--check`.
#
# The paths before `../formality-jose/` are the pure package's, at the same
# relative position in a release: `J34`–`J36` mutate the decision this
# package's verifier instantiates, so a mirror holding both tables runs each
# mutation where its theorem is stated.
MUT_LIBS=(JoseOpenssl)
mutations() {

# RFC 7515 §4.1.3 (a JWS verified under its header's own key) and RFC 7638
# (the JWK thumbprint) — what a proof of possession rests on at the JOSE layer.
mutate "J34 a header jwk carrying private members is read" ../formality-jose/Jose/Rfc/Rfc7515/HeaderJwk.lean \
  '    if (JsonValue.obj fields).hasPrivateMember then .error .privateKey' \
  '    if False then .error .privateKey' breaks:readHeaderJwk_ok
mutate "J35 the caller's algorithm allow-list is not consulted" ../formality-jose/Jose/Rfc/Rfc7515/HeaderJwk.lean \
  '  | some alg =>
    if alg ∉ allowed then .error (.algorithmNotAllowed alg)' \
  '  | some alg =>
    if False then .error (.algorithmNotAllowed alg)' breaks:verifyWithHeaderJwk_ok_iff
mutate "J36 the header jwk is not bound to the header's algorithm" ../formality-jose/Jose/Rfc/Rfc7515/HeaderJwk.lean \
  '  if k.alg ≠ alg then .error (.keyAlgorithmMismatch alg)' \
  '  if False then .error (.keyAlgorithmMismatch alg)' breaks:verifyWithHeaderJwk_ok_iff
mutate "J42 symmetricAlgSpec's implementation is the MAC-trusting verifier" JoseOpenssl/Theory/HeaderJwk.lean \
  '  impl := headerKeyDecider allowed' \
  '  impl := macTrustingDecider allowed' breaks:symmetricAlgSpec
mutate "J45 the native evaluator answers true without running the primitive" JoseOpenssl/Rfc/Rfc7515/Openssl.lean \
  'def opensslCheck : SigCheck Id := fun k m s => pure ⟨k.verifyOpenssl m s, k.verifyOpenssl_eq m s⟩' \
  'def opensslCheck : SigCheck Id := fun _ _ _ => pure ⟨true, rfl⟩' unrepresentable
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
