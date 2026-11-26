-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import JoseTest
public import CryptoOpenssl.RsaSign
public import CryptoOpenssl.Es256Sign
import Jose.Theory
import JoseOpenssl.Rfc.Rfc7515.HeaderJwk
import Jose.Rfc.Rfc7638

public section

/-!
# `josetest`'s composition root: the signing backend

The suite (`JoseTest`) is generic over its signers (`TestSigners`);
this module chooses OpenSSL's (`Crypto.Rs256.Signer.openssl`,
`Crypto.Es256.Signer.openssl`) for keys OpenSSL generates. It is the one module
of the package that names a signing backend.
-/

def main : IO UInt32 := do
  let gen : IO Crypto.SigningKey := do
    match ← Crypto.generateSigningKey with
    | .ok (_, k, _) => pure k
    | .error e => throw (IO.userError s!"OpenSSL did not generate an RSA signing key: {e}")
  let rs ← gen
  let rs2 ← gen
  let es ← Crypto.Es256.generate
  let es2 ← Crypto.Es256.generate
  runSuite { rs := .openssl rs, rs2 := .openssl rs2, es := .openssl es, es2 := .openssl es2 }
