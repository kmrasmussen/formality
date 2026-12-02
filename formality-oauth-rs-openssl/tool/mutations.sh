#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-oauth-rs-openssl's hand mutations, repeatable.
#
# Each `breaks` mutation must break the build of `OauthRsOpenssl`, where the
# theorem that rules it out is stated. The driver, its exit codes and `retire`
# are formality-core/tool/mutation-driver.sh's; the gate runs `--check`.
#
# Started 2026-11-22 with the package: R14 moved here from
# formality-oauth-rs's table with `Admission`, the subject it mutates.
MUT_LIBS=(OauthRsOpenssl)
mutations() {
# R14: the local admission takes keys of any issuer — the same rule at the
# constructor, also well formed. Refused by
# `Admission.localIssuer?_eq_issuer`, the value-level statement of the index,
# and — downstream — by `Admission.guard`, which cannot apply
# `verifyPublishedBearer` to keys of any issuer.
mutate "R14 Admission.localGrant takes keys of any issuer" OauthRsOpenssl/Introspection.lean \
  '  | localGrant (k : AsKeys x.issuer)' \
  '  | localGrant {i : Oauth.Issuer} (k : AsKeys i)' breaks:Admission.localIssuer?_eq_issuer
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
