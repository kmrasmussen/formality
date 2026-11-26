// SPDX-FileCopyrightText: 2026 The Formality Project authors
// SPDX-License-Identifier: Apache-2.0

/*
  crypto.c -- OpenSSL bindings for Lean 4: HMAC-SHA256, SHA-256, constant-time
  compare, RS256, PBKDF2, AEAD (ChaCha20-Poly1305, AES-256-GCM) and ES256
  verification (ECDSA P-256 / SHA-256).

  Why FFI rather than pure Lean:

  * SHA-256 in pure Lean would be a from-scratch implementation of a
    security-critical primitive. OpenSSL's is audited, constant-time where it
    matters, and already linked into this project's sibling packages.

  * `CRYPTO_memcmp` is the ONLY honest way to get a constant-time comparison
    here. A pure-Lean fold over ByteArray cannot promise anything: the compiler
    is free to short-circuit `&&`, `Bool` is a boxed-or-unboxed tagged value,
    and nothing in Lean's semantics forbids a branch on the data.

  Conventions, as in this project's other C bindings:
  * ByteArray is a Lean sarray: lean_sarray_cptr / lean_sarray_size to read,
    lean_alloc_sarray(1, size, capacity) to build.
  * Functions that cannot fail return plain values (no IO, no Except).
    `lean_hmac_sha256` can fail only on OOM / OpenSSL internal error, which we
    surface as an empty ByteArray -- the Lean wrapper turns that into a panic,
    since a failed HMAC must never be mistaken for a valid one.
*/

#include <lean/lean.h>
#include <openssl/hmac.h>
#include <openssl/evp.h>
#include <openssl/crypto.h>
#include <openssl/bn.h>
#include <openssl/rsa.h>
#include <openssl/core_names.h>
#include <openssl/param_build.h>
#include <openssl/pem.h>
#include <openssl/bio.h>
#include <openssl/ec.h>

#include <string.h>
#include <limits.h>

/* ------------------------------------------------------------ HMAC-SHA256 -- */

/*
  hmacSha256 : @& ByteArray -> @& ByteArray -> ByteArray

  Returns a 32-byte ByteArray, or a 0-byte ByteArray if OpenSSL failed.
  Both arguments are borrowed (@&), so we must not decref them.

  Note on empty keys: HMAC with a zero-length key is well-defined by RFC 2104
  (the key is zero-padded to the block size). OpenSSL's HMAC() accepts a NULL
  pointer with length 0, but to be safe against the documented "NULL key means
  reuse previous key" behaviour of the streaming API we pass a pointer to a
  static empty buffer instead of NULL.
*/
LEAN_EXPORT lean_obj_res lean_hmac_sha256(b_lean_obj_arg key, b_lean_obj_arg msg) {
  static const unsigned char empty[1] = {0};

  const uint8_t *kp = lean_sarray_cptr((lean_object *)key);
  size_t klen = lean_sarray_size((lean_object *)key);
  const uint8_t *mp = lean_sarray_cptr((lean_object *)msg);
  size_t mlen = lean_sarray_size((lean_object *)msg);

  if (klen == 0) kp = empty;
  if (mlen == 0) mp = empty;

  unsigned char out[EVP_MAX_MD_SIZE];
  unsigned int outlen = 0;

  unsigned char *r = HMAC(EVP_sha256(), kp, (int)klen, mp, mlen, out, &outlen);

  if (r == NULL || outlen != 32) {
    /* Signal failure with a zero-length result; the Lean side panics on it. */
    return lean_alloc_sarray(1, 0, 0);
  }

  lean_object *arr = lean_alloc_sarray(1, 32, 32);
  memcpy(lean_sarray_cptr(arr), out, 32);
  return arr;
}

/* --------------------------------------------------- constant-time equal -- */

/*
  constantTimeEq : @& ByteArray -> @& ByteArray -> Bool

  Length inequality returns false IMMEDIATELY and therefore leaks the length
  of the two inputs (specifically, whether they are equal). That is the
  standard, accepted trade-off: CRYPTO_memcmp itself requires equal lengths,
  and for our use (comparing two 32-byte HMAC tags) the length is a public
  constant anyway. The full caveat is at `Crypto.constantTimeEq` in Lean: the
  timing property is a claim about OpenSSL, not a behaviour this suite tests.

  For equal lengths, CRYPTO_memcmp does the comparison in time independent of
  the CONTENT of the buffers.
*/
LEAN_EXPORT uint8_t lean_constant_time_eq(b_lean_obj_arg a, b_lean_obj_arg b) {
  size_t alen = lean_sarray_size((lean_object *)a);
  size_t blen = lean_sarray_size((lean_object *)b);

  if (alen != blen) return 0;
  if (alen == 0) return 1;

  const uint8_t *ap = lean_sarray_cptr((lean_object *)a);
  const uint8_t *bp = lean_sarray_cptr((lean_object *)b);

  return CRYPTO_memcmp(ap, bp, alen) == 0 ? 1 : 0;
}

/* ------------------------------------------------------------- SHA-256 ---- */

/*
  sha256 : @& ByteArray -> ByteArray

  Exposed mainly so the test suite can check the FFI wiring against known
  digests, and because callers signing structured payloads sometimes want a
  plain hash. Same empty-result-means-failure convention as above.
*/
LEAN_EXPORT lean_obj_res lean_sha256(b_lean_obj_arg msg) {
  static const unsigned char empty[1] = {0};

  const uint8_t *mp = lean_sarray_cptr((lean_object *)msg);
  size_t mlen = lean_sarray_size((lean_object *)msg);
  if (mlen == 0) mp = empty;

  unsigned char out[EVP_MAX_MD_SIZE];
  unsigned int outlen = 0;

  EVP_MD_CTX *ctx = EVP_MD_CTX_new();
  if (ctx == NULL) return lean_alloc_sarray(1, 0, 0);

  int ok = EVP_DigestInit_ex(ctx, EVP_sha256(), NULL)
        && EVP_DigestUpdate(ctx, mp, mlen)
        && EVP_DigestFinal_ex(ctx, out, &outlen);
  EVP_MD_CTX_free(ctx);

  if (!ok || outlen != 32) return lean_alloc_sarray(1, 0, 0);

  lean_object *arr = lean_alloc_sarray(1, 32, 32);
  memcpy(lean_sarray_cptr(arr), out, 32);
  return arr;
}

/* --------------------------------------------------------- secure random --

  REMOVED 2026-09-14 by the FFI-surface audit (see ../FFI.md).

  `lean_openssl_random_bytes` bound OpenSSL's RAND_bytes as a second CSPRNG.
  It went because it failed the audit's second criterion -- *an FFI thing that
  could be inside Lean and is not*. Lean 4.33 already ships
  `Std.Internal.UV.System.random` (libuv's uv_random, `getrandom(2)` on Linux),
  which was already this package's default source, and a tree-wide grep found
  the OpenSSL one had NO production caller: its only use was the test written
  to exercise it.

  Note what this did NOT achieve, because the honest version is narrower than
  the satisfying one: the replacement is itself `@[extern "lean_uv_random"]`,
  so secure randomness still comes from C. What went away is 18 lines of C and
  one trusted declaration that THIS project owned, reviewed and had to keep
  right. Trust moved to the toolchain; it was not deleted.
*/

/* --------------------------------------------------- RS256 verification --- */

/*
  rs256Verify : @& ByteArray -> @& ByteArray -> @& ByteArray -> @& ByteArray -> UInt8

  RSASSA-PKCS1-v1_5 with SHA-256 -- the JWA "RS256" algorithm (RFC 7518 s3.3).
  VERIFY ONLY. There is deliberately no signing counterpart: an OpenID Connect
  relying party verifies ID tokens and never holds an RSA private key, and not
  binding the signing side keeps private-key handling out of this address space
  entirely.

  Added for an OpenID Connect relying party. Google's discovery document
  advertises "id_token_signing_alg_values_supported": ["RS256"] and nothing
  else, so an ID token from Google cannot be verified with HMAC. Without this
  the relying party would have to either skip signature verification -- a
  total authentication bypass -- or hand-roll RSA, which is worse.

  Key material arrives as a JWK (RFC 7517): base64url big-endian modulus "n"
  and exponent "e", NOT a PEM SubjectPublicKeyInfo. OpenSSL 3.x's
  EVP_PKEY_fromdata builds a public EVP_PKEY straight from those, so no DER is
  hand-assembled here. (Confirmed against OpenSSL 3.6.2 on this machine.)

  Arguments, in order:
    n    -- RSA modulus, big-endian unsigned
    e    -- RSA public exponent, big-endian unsigned
    msg  -- the JWS Signing Input: ASCII(BASE64URL(header) || '.' || BASE64URL(payload))
            (RFC 7515 s5.2 step 8 -- exactly these bytes are hashed)
    sig  -- the decoded JWS Signature octets

  Returns 1 iff the signature is VALID; 0 for everything else -- bad signature,
  malformed key, allocation failure, unsupported parameters. Collapsing every
  failure to "not valid" is deliberate: no code path can turn an internal error
  into an accepted signature, and a caller gets no oracle distinguishing "bad
  key" from "bad signature".
*/
LEAN_EXPORT uint8_t lean_rs256_verify(b_lean_obj_arg n_arr,
                                      b_lean_obj_arg e_arr,
                                      b_lean_obj_arg msg_arr,
                                      b_lean_obj_arg sig_arr) {
  uint8_t result = 0;

  BIGNUM *n = NULL, *e = NULL;
  OSSL_PARAM_BLD *bld = NULL;
  OSSL_PARAM *params = NULL;
  EVP_PKEY_CTX *pctx = NULL;
  EVP_PKEY *pkey = NULL;
  EVP_MD_CTX *mdctx = NULL;

  size_t nlen = lean_sarray_size((lean_object *)n_arr);
  size_t elen = lean_sarray_size((lean_object *)e_arr);
  size_t mlen = lean_sarray_size((lean_object *)msg_arr);
  size_t slen = lean_sarray_size((lean_object *)sig_arr);

  /* A zero-length modulus or exponent is not a key; a zero-length signature is
     never valid. Reject before touching OpenSSL. */
  if (nlen == 0 || elen == 0 || slen == 0) return 0;

  /* Bound attacker-controlled sizes rather than letting OpenSSL allocate on
     them. 2048 bytes is a 16384-bit modulus; Google's are 256 (RSA-2048). */
  if (nlen > 2048 || elen > 8) return 0;

  const uint8_t *np = lean_sarray_cptr((lean_object *)n_arr);
  const uint8_t *ep = lean_sarray_cptr((lean_object *)e_arr);
  const uint8_t *mp = lean_sarray_cptr((lean_object *)msg_arr);
  const uint8_t *sp = lean_sarray_cptr((lean_object *)sig_arr);

  n = BN_bin2bn(np, (int)nlen, NULL);
  e = BN_bin2bn(ep, (int)elen, NULL);
  if (n == NULL || e == NULL) goto done;

  bld = OSSL_PARAM_BLD_new();
  if (bld == NULL) goto done;
  if (!OSSL_PARAM_BLD_push_BN(bld, OSSL_PKEY_PARAM_RSA_N, n)) goto done;
  if (!OSSL_PARAM_BLD_push_BN(bld, OSSL_PKEY_PARAM_RSA_E, e)) goto done;
  params = OSSL_PARAM_BLD_to_param(bld);
  if (params == NULL) goto done;

  pctx = EVP_PKEY_CTX_new_from_name(NULL, "RSA", NULL);
  if (pctx == NULL) goto done;
  if (EVP_PKEY_fromdata_init(pctx) <= 0) goto done;
  if (EVP_PKEY_fromdata(pctx, &pkey, EVP_PKEY_PUBLIC_KEY, params) <= 0) goto done;
  if (pkey == NULL) goto done;

  /* EVP_DigestVerifyInit defaults to PKCS1-v1_5 padding for an RSA key, which
     is exactly what RS256 denotes. PSS would be "PS256" -- a different alg. */
  mdctx = EVP_MD_CTX_new();
  if (mdctx == NULL) goto done;
  if (EVP_DigestVerifyInit(mdctx, NULL, EVP_sha256(), NULL, pkey) <= 0) goto done;

  {
    static const unsigned char empty[1] = {0};
    const unsigned char *msgp = (mlen == 0) ? empty : (const unsigned char *)mp;
    /* 1 = valid, 0 = mismatch, <0 = error. Only an exact 1 is accepted. */
    result = (EVP_DigestVerify(mdctx, (const unsigned char *)sp, slen,
                               msgp, mlen) == 1) ? 1 : 0;
  }

done:
  if (mdctx) EVP_MD_CTX_free(mdctx);
  if (pkey) EVP_PKEY_free(pkey);
  if (pctx) EVP_PKEY_CTX_free(pctx);
  if (params) OSSL_PARAM_free(params);
  if (bld) OSSL_PARAM_BLD_free(bld);
  if (e) BN_free(e);
  if (n) BN_free(n);
  return result;
}

/* ------------------------------------------------------- PBKDF2-HMAC-SHA256 -- */

/*
  pbkdf2Sha256 : @& ByteArray -> @& ByteArray -> UInt32 -> UInt32 -> ByteArray

  PBKDF2 (RFC 8018 §5.2) with HMAC-SHA-256 as the PRF, via OpenSSL's
  PKCS5_PBKDF2_HMAC. Added for a PostgreSQL client, whose SCRAM-SHA-256
  authentication (RFC 5802 §2.2) needs

      SaltedPassword := Hi(Normalize(password), salt, i)

  where RFC 5802 defines Hi(str, salt, i) as exactly PBKDF2 with the
  mechanism's hash and dkLen equal to the hash output size. So this is not
  merely "close enough" to Hi -- it is Hi, and RFC 5802 §2.2 says so:
  "Hi() is, essentially, PBKDF2 [RFC2898] with HMAC() as the pseudorandom
  function (PRF) and with dkLen == output length of HMAC() == output length
  of H()."

  Why FFI rather than iterating formality-crypto's own hmacSha256 in Lean:
  the standing rule is to never hand-roll crypto that exists at a reputable
  level. A Lean loop would be a correct-looking reimplementation of a
  key-derivation function whose entire job is to be slow in a specific,
  carefully-specified way, and it would be slow in the WRONG way -- one
  ByteArray allocation per iteration, 4096 iterations per connection.
  OpenSSL's is the audited, constant-folded one.

  Both byte-array arguments are borrowed (@&); we must not decref them.
  Failure (OOM, bad parameters) is signalled as a zero-length result, the
  same convention as lean_hmac_sha256, and the Lean wrapper panics on it:
  a silently-wrong derived key would turn an infrastructure failure into an
  authentication failure that looks like a wrong password.

  `iterations` and `dkLen` arrive as UInt32 because PKCS5_PBKDF2_HMAC takes
  `int`; the Lean wrapper range-checks both before calling, so the casts
  below cannot produce a negative int.
*/
LEAN_EXPORT lean_obj_res lean_pbkdf2_sha256(b_lean_obj_arg pass, b_lean_obj_arg salt,
                                            uint32_t iterations, uint32_t dklen) {
  static const unsigned char empty[1] = {0};

  const uint8_t *pp = lean_sarray_cptr((lean_object *)pass);
  size_t plen = lean_sarray_size((lean_object *)pass);
  const uint8_t *sp = lean_sarray_cptr((lean_object *)salt);
  size_t slen = lean_sarray_size((lean_object *)salt);

  if (plen == 0) pp = empty;
  if (slen == 0) sp = empty;

  /* Defensive: the Lean wrapper already enforces these, but a C function that
     is only safe because of its caller is a latent bug. */
  if (iterations == 0 || iterations > 100000000u ||
      dklen == 0 || dklen > 4096u) {
    return lean_alloc_sarray(1, 0, 0);
  }

  lean_object *arr = lean_alloc_sarray(1, dklen, dklen);

  int ok = PKCS5_PBKDF2_HMAC((const char *)pp, (int)plen,
                             (const unsigned char *)sp, (int)slen,
                             (int)iterations, EVP_sha256(),
                             (int)dklen, lean_sarray_cptr(arr));

  if (ok != 1) {
    lean_dec_ref(arr);
    return lean_alloc_sarray(1, 0, 0);
  }
  return arr;
}


/* ------------------------------------------------------ RS256 signing --- */

/*
  Added 2026-10-13 for the authorization-server side.

  The verify-only stance above was right for the caller it was written for: a
  relying party never holds a private key. An AUTHORIZATION SERVER is the
  caller that changes it -- it issues access tokens, and an access token a
  third-party resource server can check needs an asymmetric signature (RFC 9068
  s2.1: RS256 MUST be supported). The alternatives were worse:
    * out of process (`openssl dgst -sign`, as a mock server does): a subprocess per
      token, a binary on PATH as a runtime dependency (the 2026-09-10 outage),
      and the key re-read from disk on every request;
    * HS256: a second verifier family beside RS256 in the same tree, which is
      the precondition for algorithm confusion, and a shared secret every
      resource server must hold.

  Thin by the project's own criterion for an FFI binding: parse the key
  (OpenSSL's PEM reader -- not a
  DER parser of ours), refuse anything that is not RSA, sign. No policy beyond
  "is this an RSA key", which must be here because EVP_DigestSign with an EC
  key would silently produce an ECDSA signature under an RS256 header.

  The key arrives as PEM bytes on every call; there is no long-lived EVP_PKEY
  object. Re-parsing costs microseconds and keeps the binding stateless (no
  external class, no finalizer, no use-after-free surface). The PEM bytes do
  live in a Lean ByteArray, which is not zeroised on free: a GC-managed array
  has no destructor hook here, so key material outlives the call in the heap.
*/

/* Never prompt. OpenSSL's default passphrase callback reads the TERMINAL; a
   server whose key happens to be encrypted would block on a tty forever.
   Returning 0 makes an encrypted key a load failure instead. */
static int no_passphrase(char *buf, int size, int rwflag, void *u) {
  (void)buf; (void)size; (void)rwflag; (void)u;
  return 0;
}

/* Parse a PEM private key and insist it is RSA. NULL on any failure. */
static EVP_PKEY *load_rsa_private(b_lean_obj_arg pem_arr) {
  size_t plen = lean_sarray_size((lean_object *)pem_arr);
  if (plen == 0 || plen > 65536) return NULL;
  BIO *bio = BIO_new_mem_buf(lean_sarray_cptr((lean_object *)pem_arr), (int)plen);
  if (bio == NULL) return NULL;
  EVP_PKEY *pkey = PEM_read_bio_PrivateKey(bio, NULL, no_passphrase, NULL);
  BIO_free(bio);
  if (pkey == NULL) return NULL;
  if (!EVP_PKEY_is_a(pkey, "RSA")) { EVP_PKEY_free(pkey); return NULL; }
  return pkey;
}

/*
  rs256Sign : @& ByteArray -> @& ByteArray -> ByteArray

  RSASSA-PKCS1-v1_5 with SHA-256 over `msg` under the PEM RSA private key.
  PKCS#1 v1.5 signing is DETERMINISTIC, so the output is a function of
  (key, msg) -- which is what lets the Lean side declare this pure, and what
  lets the test suite compare it byte-for-byte against `openssl dgst -sign`.

  Returns the signature, or an EMPTY ByteArray on any failure (bad PEM, not
  RSA, encrypted key, OpenSSL error). Empty is never a valid RS256 signature,
  so a failure cannot be mistaken for one.
*/
LEAN_EXPORT lean_obj_res lean_rs256_sign(b_lean_obj_arg pem_arr, b_lean_obj_arg msg_arr) {
  lean_object *out = NULL;
  EVP_MD_CTX *mdctx = NULL;
  EVP_PKEY *pkey = load_rsa_private(pem_arr);
  if (pkey == NULL) goto fail;

  static const unsigned char empty[1] = {0};
  size_t mlen = lean_sarray_size((lean_object *)msg_arr);
  const unsigned char *mp = mlen == 0 ? empty
                          : (const unsigned char *)lean_sarray_cptr((lean_object *)msg_arr);

  mdctx = EVP_MD_CTX_new();
  if (mdctx == NULL) goto fail;
  if (EVP_DigestSignInit(mdctx, NULL, EVP_sha256(), NULL, pkey) <= 0) goto fail;
  size_t siglen = 0;
  if (EVP_DigestSign(mdctx, NULL, &siglen, mp, mlen) <= 0) goto fail;
  out = lean_alloc_sarray(1, siglen, siglen);
  if (EVP_DigestSign(mdctx, lean_sarray_cptr(out), &siglen, mp, mlen) <= 0) goto fail;
  lean_sarray_set_size(out, siglen);
  EVP_MD_CTX_free(mdctx);
  EVP_PKEY_free(pkey);
  return out;

fail:
  if (out) lean_dec_ref(out);
  if (mdctx) EVP_MD_CTX_free(mdctx);
  if (pkey) EVP_PKEY_free(pkey);
  return lean_alloc_sarray(1, 0, 0);
}

/* Big-endian unsigned bytes of one RSA public parameter; empty on failure. */
static lean_object *rsa_param(EVP_PKEY *pkey, const char *name) {
  BIGNUM *bn = NULL;
  if (EVP_PKEY_get_bn_param(pkey, name, &bn) != 1 || bn == NULL) return lean_alloc_sarray(1, 0, 0);
  int len = BN_num_bytes(bn);
  lean_object *arr = lean_alloc_sarray(1, (size_t)len, (size_t)len);
  BN_bn2bin(bn, lean_sarray_cptr(arr));
  BN_free(bn);
  return arr;
}

/*
  rsaPublicOf : @& ByteArray -> ByteArray x ByteArray

  The public half (n, e) of a PEM RSA private key -- what a JWK publishes
  (RFC 7517 s9.3 / RFC 7518 s6.3.1). Derived from the SAME key that signs, so
  the JWKS an authorization server publishes and the signatures it produces are
  one fact rather than two files that happen to match. (A mock server derives
  the modulus by parsing `openssl rsa -modulus` hex output and hard-codes
  e = AQAB.)

  Both components are empty on any failure.
*/
LEAN_EXPORT lean_obj_res lean_rsa_public_of(b_lean_obj_arg pem_arr) {
  lean_object *pair = lean_alloc_ctor(0, 2, 0);
  EVP_PKEY *pkey = load_rsa_private(pem_arr);
  if (pkey == NULL) {
    lean_ctor_set(pair, 0, lean_alloc_sarray(1, 0, 0));
    lean_ctor_set(pair, 1, lean_alloc_sarray(1, 0, 0));
    return pair;
  }
  lean_ctor_set(pair, 0, rsa_param(pkey, OSSL_PKEY_PARAM_RSA_N));
  lean_ctor_set(pair, 1, rsa_param(pkey, OSSL_PKEY_PARAM_RSA_E));
  EVP_PKEY_free(pkey);
  return pair;
}

/*
  rsaGeneratePem : UInt32 -> IO ByteArray   (Lean side: Crypto.generateRsaKeyPem)

  A fresh RSA private key of `bits` bits, as PKCS#8 PEM text, from OpenSSL's
  own generator (EVP_RSA_gen: e = 65537, OpenSSL's DRBG). Added with the
  signing bindings so an authorization server can create its key on first boot
  without an `openssl` binary on PATH -- the dependency that caused the
  2026-09-10 outage. Empty on any failure. The bit-size policy (>= 2048) is in
  Lean.
*/
LEAN_EXPORT lean_obj_res lean_rsa_generate_pem(uint32_t bits, lean_obj_arg w) {
  (void)w;
  EVP_PKEY *pkey = EVP_RSA_gen(bits);
  if (pkey == NULL) return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
  BIO *bio = BIO_new(BIO_s_mem());
  lean_object *out = NULL;
  if (bio != NULL && PEM_write_bio_PrivateKey(bio, pkey, NULL, NULL, 0, NULL, NULL) == 1) {
    char *data = NULL;
    long len = BIO_get_mem_data(bio, &data);
    if (len > 0 && data != NULL) {
      out = lean_alloc_sarray(1, (size_t)len, (size_t)len);
      memcpy(lean_sarray_cptr(out), data, (size_t)len);
    }
  }
  if (bio) BIO_free(bio);
  EVP_PKEY_free(pkey);
  return lean_io_result_mk_ok(out ? out : lean_alloc_sarray(1, 0, 0));
}


/* ----------------------------------------------------------------- AEAD --- */

/*
  Added 2026-10-15 for a protocol server's sealed `requestState`, which was
  signed but readable by the client. Two bindings, seal and open, over
  OpenSSL's generic EVP AEAD interface:

    ChaCha20-Poly1305   RFC 8439 s2.8       ("ChaCha20-Poly1305")
    AES-256-GCM         NIST SP 800-38D     ("AES-256-GCM")

  The ALGORITHM is chosen in Lean, from a closed enumeration (`Crypto.Aead.Alg`),
  and arrives here as OpenSSL's fetch name. That keeps this file free of any
  per-algorithm branch: the C does not know which algorithms exist, only how to
  drive an EVP AEAD. Defensively, it still refuses a cipher that is not an
  AEAD, or whose key or IV length differs from the bytes supplied -- a C
  function that is only safe because of its caller is a latent bug (the
  pbkdf2 rule, FFI.md).

  What OpenSSL owns, and this file does not touch:
    * the tag comparison on open (constant-time inside OpenSSL: CRYPTO_memcmp
      in both the ChaCha20-Poly1305 and the GCM providers);
    * the keystream, the MAC, the length encoding of RFC 8439 s2.8 / the GHASH
      length block of SP 800-38D.

  What this file guarantees beyond OpenSSL:
    * `open` never hands back plaintext whose tag failed: the buffer is
      cleansed and freed, and `none` is returned. EVP decrypts BEFORE the tag
      is checked (DecryptUpdate writes plaintext, DecryptFinal verifies), so
      returning the buffer on a failed Final would be the release-of-
      unverified-plaintext bug. It is the single most important line here.
    * every failure -- wrong lengths, allocation, bad tag -- is the same
      `none`, so a caller has no oracle separating them.

  Lengths are `int` in the EVP API. Both directions refuse inputs above
  INT_MAX - 16 here and (tighter) in Lean, so no cast below can go negative.
*/

#define AEAD_TAG_BYTES 16

/* Fetch an AEAD cipher by name and check it matches the key and nonce we were
   handed. NULL (and nothing to free) if any of that fails. */
static EVP_CIPHER *aead_fetch(b_lean_obj_arg name, size_t klen, size_t nlen) {
  EVP_CIPHER *c = EVP_CIPHER_fetch(NULL, lean_string_cstr(name), NULL);
  if (c == NULL) return NULL;
  if ((EVP_CIPHER_get_flags(c) & EVP_CIPH_FLAG_AEAD_CIPHER) == 0
      || (size_t)EVP_CIPHER_get_key_length(c) != klen
      || (size_t)EVP_CIPHER_get_iv_length(c) != nlen) {
    EVP_CIPHER_free(c);
    return NULL;
  }
  return c;
}

/*
  aeadSeal : @& String -> @& ByteArray -> @& ByteArray -> @& ByteArray -> @& ByteArray -> ByteArray

  (name, key, nonce, aad, plaintext) |-> ciphertext || tag  (|plaintext| + 16 bytes)

  EMPTY on any failure. An empty result is never a valid sealing (every
  sealing is at least the 16-byte tag), so the Lean wrapper can tell, and a
  failure cannot be mistaken for a ciphertext.
*/
LEAN_EXPORT lean_obj_res lean_aead_seal(b_lean_obj_arg name, b_lean_obj_arg key,
                                        b_lean_obj_arg nonce, b_lean_obj_arg aad,
                                        b_lean_obj_arg pt) {
  static const unsigned char empty[1] = {0};
  size_t alen = lean_sarray_size((lean_object *)aad);
  size_t plen = lean_sarray_size((lean_object *)pt);
  if (alen > (size_t)INT_MAX - AEAD_TAG_BYTES || plen > (size_t)INT_MAX - AEAD_TAG_BYTES)
    return lean_alloc_sarray(1, 0, 0);

  EVP_CIPHER *c = aead_fetch(name, lean_sarray_size((lean_object *)key),
                             lean_sarray_size((lean_object *)nonce));
  if (c == NULL) return lean_alloc_sarray(1, 0, 0);
  EVP_CIPHER_CTX *ctx = EVP_CIPHER_CTX_new();
  lean_object *out = lean_alloc_sarray(1, plen + AEAD_TAG_BYTES, plen + AEAD_TAG_BYTES);
  unsigned char *op = lean_sarray_cptr(out);
  const unsigned char *ap = alen ? lean_sarray_cptr((lean_object *)aad) : empty;
  const unsigned char *pp = plen ? lean_sarray_cptr((lean_object *)pt) : empty;
  int n = 0, fin = 0;

  int ok = ctx != NULL
    && EVP_EncryptInit_ex2(ctx, c, lean_sarray_cptr((lean_object *)key),
                           lean_sarray_cptr((lean_object *)nonce), NULL) == 1
    && EVP_EncryptUpdate(ctx, NULL, &n, ap, (int)alen) == 1
    && EVP_EncryptUpdate(ctx, op, &n, pp, (int)plen) == 1
    && EVP_EncryptFinal_ex(ctx, op + n, &fin) == 1
    && (size_t)(n + fin) == plen
    && EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_GET_TAG, AEAD_TAG_BYTES, op + plen) == 1;

  EVP_CIPHER_CTX_free(ctx);
  EVP_CIPHER_free(c);
  if (!ok) {
    lean_dec_ref(out);
    return lean_alloc_sarray(1, 0, 0);
  }
  return out;
}

/*
  aeadOpen : @& String -> @& ByteArray -> @& ByteArray -> @& ByteArray -> @& ByteArray -> Option ByteArray

  (name, key, nonce, aad, ciphertext || tag) |-> some plaintext, iff the tag
  verifies under (key, nonce, aad); `none` otherwise -- including input
  shorter than a tag, and every internal failure.
*/
LEAN_EXPORT lean_obj_res lean_aead_open(b_lean_obj_arg name, b_lean_obj_arg key,
                                        b_lean_obj_arg nonce, b_lean_obj_arg aad,
                                        b_lean_obj_arg sealed) {
  static const unsigned char empty[1] = {0};
  size_t alen = lean_sarray_size((lean_object *)aad);
  size_t slen = lean_sarray_size((lean_object *)sealed);
  if (slen < AEAD_TAG_BYTES || alen > (size_t)INT_MAX - AEAD_TAG_BYTES
      || slen > (size_t)INT_MAX)
    return lean_box(0);
  size_t clen = slen - AEAD_TAG_BYTES;

  EVP_CIPHER *c = aead_fetch(name, lean_sarray_size((lean_object *)key),
                             lean_sarray_size((lean_object *)nonce));
  if (c == NULL) return lean_box(0);
  EVP_CIPHER_CTX *ctx = EVP_CIPHER_CTX_new();
  lean_object *out = lean_alloc_sarray(1, clen, clen);
  unsigned char *op = lean_sarray_cptr(out);
  const unsigned char *sp = lean_sarray_cptr((lean_object *)sealed);
  const unsigned char *ap = alen ? lean_sarray_cptr((lean_object *)aad) : empty;
  int n = 0, fin = 0;

  /* The tag is the trailing 16 bytes. SET_TAG wants a non-const pointer for a
     buffer it only reads; copy it rather than cast away const. */
  unsigned char tag[AEAD_TAG_BYTES];
  memcpy(tag, sp + clen, AEAD_TAG_BYTES);

  int ok = ctx != NULL
    && EVP_DecryptInit_ex2(ctx, c, lean_sarray_cptr((lean_object *)key),
                           lean_sarray_cptr((lean_object *)nonce), NULL) == 1
    && EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_SET_TAG, AEAD_TAG_BYTES, tag) == 1
    && EVP_DecryptUpdate(ctx, NULL, &n, ap, (int)alen) == 1
    && EVP_DecryptUpdate(ctx, op, &n, clen ? sp : empty, (int)clen) == 1
    /* The tag is checked HERE. Anything written to `op` above is unverified. */
    && EVP_DecryptFinal_ex(ctx, op + n, &fin) == 1
    && (size_t)(n + fin) == clen;

  EVP_CIPHER_CTX_free(ctx);
  EVP_CIPHER_free(c);
  if (!ok) {
    OPENSSL_cleanse(op, clen);   /* never release unverified plaintext */
    lean_dec_ref(out);
    return lean_box(0);
  }
  lean_object *some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, out);
  return some;
}

/* ------------------------------------------------- ES256: ECDSA P-256 verify -- */

/*
  p256PublicCheck : @& ByteArray -> @& ByteArray -> Bool
  es256Verify     : @& ByteArray -> @& ByteArray -> @& ByteArray -> @& ByteArray -> Bool

  Added 2026-11-07 for the passkey rung of the authentication ladder.
  Lean's side is `Crypto/Es256.lean`; read its header for what is ASSUMED of
  these two functions (the axioms `OpenSsl.pointCheck_iff` and
  `OpenSsl.verify_negS`).

  The public key arrives as the two 32-octet affine coordinates (SEC1 §2.3.5
  field elements, as COSE's EC2 key carries them, RFC 9053 §7.1.1). It is
  handed to OpenSSL as the uncompressed point 04 || x || y, the encoding
  EVP_PKEY_fromdata reads for OSSL_PKEY_PARAM_PUB_KEY, and then
  EVP_PKEY_public_check runs OpenSSL's FULL public-key validation (point not
  at infinity, coordinates below p, on the curve, n*Q = O). WE DO NO CURVE
  ARITHMETIC: whether (x, y) is a point is OpenSSL's decision, here and
  nowhere else.

  The signature arrives as R || S (64 octets, each half a 32-octet big-endian
  integer already known by Lean's TYPES to lie in [1, n-1]). Neither wire
  encoding reaches OpenSSL's parsers: the DER that WebAuthn sends was read by
  Lean's proved reader (`Crypto.Es256.decodeDer_iff`), and the DER handed to
  EVP_DigestVerify below is the one i2d_ECDSA_SIG writes from the two
  integers. So OpenSSL's leniency or strictness about DER is not on the path.

  Every failure is 0 (false), as for lean_rs256_verify: a malformed key, an
  allocation failure and a bad signature are one answer, the safe one.
*/

/* The P-256 public key (x, y), or NULL if OpenSSL refuses it. */
static EVP_PKEY *p256_public_key(b_lean_obj_arg x, b_lean_obj_arg y) {
  if (lean_sarray_size(x) != 32 || lean_sarray_size(y) != 32) return NULL;
  unsigned char pub[65];
  pub[0] = 0x04;
  memcpy(pub + 1, lean_sarray_cptr((lean_object *)x), 32);
  memcpy(pub + 33, lean_sarray_cptr((lean_object *)y), 32);
  OSSL_PARAM params[] = {
    OSSL_PARAM_construct_utf8_string(OSSL_PKEY_PARAM_GROUP_NAME, (char *)"P-256", 0),
    OSSL_PARAM_construct_octet_string(OSSL_PKEY_PARAM_PUB_KEY, pub, sizeof pub),
    OSSL_PARAM_construct_end()
  };
  EVP_PKEY *pkey = NULL;
  EVP_PKEY_CTX *check = NULL;
  EVP_PKEY_CTX *ctx = EVP_PKEY_CTX_new_from_name(NULL, "EC", NULL);
  int ok = ctx != NULL
    && EVP_PKEY_fromdata_init(ctx) == 1
    && EVP_PKEY_fromdata(ctx, &pkey, EVP_PKEY_PUBLIC_KEY, params) == 1
    && (check = EVP_PKEY_CTX_new_from_pkey(NULL, pkey, NULL)) != NULL
    /* Full validation, not EVP_PKEY_public_check_quick. */
    && EVP_PKEY_public_check(check) == 1;
  EVP_PKEY_CTX_free(check);
  EVP_PKEY_CTX_free(ctx);
  if (!ok) {
    EVP_PKEY_free(pkey);
    return NULL;
  }
  return pkey;
}

LEAN_EXPORT uint8_t lean_p256_public_check(b_lean_obj_arg x, b_lean_obj_arg y) {
  EVP_PKEY *pkey = p256_public_key(x, y);
  EVP_PKEY_free(pkey);
  return pkey != NULL;
}

LEAN_EXPORT uint8_t lean_es256_verify(b_lean_obj_arg x, b_lean_obj_arg y,
                                      b_lean_obj_arg msg_arr, b_lean_obj_arg rs_arr) {
  if (lean_sarray_size((lean_object *)rs_arr) != 64) return 0;
  EVP_PKEY *pkey = p256_public_key(x, y);
  if (pkey == NULL) return 0;

  static const unsigned char empty[1] = {0};
  size_t mlen = lean_sarray_size((lean_object *)msg_arr);
  const unsigned char *mp = mlen ? lean_sarray_cptr((lean_object *)msg_arr) : empty;
  const unsigned char *sp = lean_sarray_cptr((lean_object *)rs_arr);
  BIGNUM *r = BN_bin2bn(sp, 32, NULL);
  BIGNUM *s = BN_bin2bn(sp + 32, 32, NULL);
  ECDSA_SIG *sig = ECDSA_SIG_new();
  EVP_MD_CTX *md = EVP_MD_CTX_new();
  unsigned char *der = NULL;
  int derlen = 0;

  /* ECDSA_SIG_set0 takes ownership of r and s on success. */
  int owned = r != NULL && s != NULL && sig != NULL && ECDSA_SIG_set0(sig, r, s) == 1;
  int ok = owned
    && (derlen = i2d_ECDSA_SIG(sig, &der)) > 0
    && md != NULL
    && EVP_DigestVerifyInit(md, NULL, EVP_sha256(), NULL, pkey) == 1
    /* 1 = valid, 0 = mismatch, <0 = error. Only an exact 1 is accepted. */
    && EVP_DigestVerify(md, der, (size_t)derlen, mp, mlen) == 1;

  if (!owned) {
    BN_free(r);
    BN_free(s);
  }
  OPENSSL_free(der);
  EVP_MD_CTX_free(md);
  ECDSA_SIG_free(sig);
  EVP_PKEY_free(pkey);
  return ok;
}

/* ---------------------------------------- ES256: ECDSA P-256 sign, keygen -- */

/*
  es256Generate : IO ByteArray                                  (96 octets: d || x || y)
  es256Sign     : @& ByteArray -> @& ByteArray -> @& ByteArray -> @& ByteArray -> IO ByteArray

  Added 2026-11-09 for the passkey rung: the SIGNING half of ES256, for
  a software authenticator (the passkey routes' end-to-end tests drive the
  real WebAuthn RP with a key that signs per WebAuthn L3 §6.3.3 / §7.2 step
  21's message) and for any later issuer of ES256 JWS. Lean's side is
  `Crypto/Es256Sign.lean`, a module `Crypto` does not import — the same
  separation as `lean_rs256_sign`: a relying party never has a signing
  function in scope, though the symbol is linked into every binary that links
  this library (one `extern_lib` per package).

  Keys are made by OpenSSL (EVP_EC_gen, its CSPRNG). WE DO NO CURVE
  ARITHMETIC here either: the public point of a generated key is OpenSSL's,
  and a signature is EVP_DigestSign's (SHA-256, then ECDSA, random k from
  OpenSSL's DRBG). The output is the ASN.1 DER Ecdsa-Sig-Value (RFC 3279
  §2.2.3), the encoding WebAuthn's §6.5.5 sends.

  Every failure is the EMPTY array, which the Lean side turns into an IO
  error: an allocation failure and a key OpenSSL refuses are one answer. The
  private scalar never leaves the call except in the generated 96 octets,
  which the Lean side keeps in a structure with no Repr and no ToString.
*/

static lean_obj_res es256_empty_io(void) {
  return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
}

LEAN_EXPORT lean_obj_res lean_es256_generate(lean_obj_arg w) {
  EVP_PKEY *pkey = EVP_EC_gen("P-256");
  BIGNUM *d = NULL;
  unsigned char pub[65];
  size_t publen = 0;
  int ok = pkey != NULL
    && EVP_PKEY_get_bn_param(pkey, OSSL_PKEY_PARAM_PRIV_KEY, &d) == 1
    && EVP_PKEY_get_octet_string_param(pkey, OSSL_PKEY_PARAM_ENCODED_PUBLIC_KEY,
                                       pub, sizeof pub, &publen) == 1
    && publen == 65 && pub[0] == 0x04;
  if (!ok) {
    BN_clear_free(d);
    EVP_PKEY_free(pkey);
    return es256_empty_io();
  }
  lean_object *out = lean_alloc_sarray(1, 96, 96);
  unsigned char *op = lean_sarray_cptr(out);
  if (BN_bn2binpad(d, op, 32) != 32) {
    OPENSSL_cleanse(op, 96);
    lean_dec_ref(out);
    BN_clear_free(d);
    EVP_PKEY_free(pkey);
    return es256_empty_io();
  }
  memcpy(op + 32, pub + 1, 64);
  BN_clear_free(d);
  EVP_PKEY_free(pkey);
  return lean_io_result_mk_ok(out);
}

/*
  es256LoadPem : @& ByteArray -> ByteArray   (Lean side: Crypto.Es256.SigningKey.load)

  A PEM (PKCS#8 or SEC 1) EC private key ON P-256, as 96 octets d || x || y --
  the layout `lean_es256_generate` returns, so both are admitted by one Lean
  path (the point checked, the self-probe). Empty on any failure: unreadable,
  encrypted (no passphrase is ever prompted for), not EC, or another curve.
  A host that holds an ES256 key across restarts (a Worker's native twin
  reading the deployment's SIGNING_KEYS) needs a loader.
*/
LEAN_EXPORT lean_obj_res lean_es256_load_pem(b_lean_obj_arg pem_arr) {
  size_t plen = lean_sarray_size((lean_object *)pem_arr);
  if (plen == 0 || plen > 65536) return lean_alloc_sarray(1, 0, 0);
  BIO *bio = BIO_new_mem_buf(lean_sarray_cptr((lean_object *)pem_arr), (int)plen);
  if (bio == NULL) return lean_alloc_sarray(1, 0, 0);
  EVP_PKEY *pkey = PEM_read_bio_PrivateKey(bio, NULL, no_passphrase, NULL);
  BIO_free(bio);
  BIGNUM *d = NULL;
  unsigned char pub[65];
  size_t publen = 0;
  char group[32];
  size_t glen = 0;
  int ok = pkey != NULL && EVP_PKEY_is_a(pkey, "EC")
    && EVP_PKEY_get_utf8_string_param(pkey, OSSL_PKEY_PARAM_GROUP_NAME, group, sizeof group, &glen) == 1
    && strcmp(group, "prime256v1") == 0
    && EVP_PKEY_get_bn_param(pkey, OSSL_PKEY_PARAM_PRIV_KEY, &d) == 1
    && EVP_PKEY_get_octet_string_param(pkey, OSSL_PKEY_PARAM_ENCODED_PUBLIC_KEY,
                                       pub, sizeof pub, &publen) == 1
    && publen == 65 && pub[0] == 0x04;
  lean_object *out = NULL;
  if (ok) {
    out = lean_alloc_sarray(1, 96, 96);
    unsigned char *op = lean_sarray_cptr(out);
    if (BN_bn2binpad(d, op, 32) == 32) {
      memcpy(op + 32, pub + 1, 64);
    } else {
      OPENSSL_cleanse(op, 96);
      lean_dec_ref(out);
      out = NULL;
    }
  }
  BN_clear_free(d);
  EVP_PKEY_free(pkey);
  return out != NULL ? out : lean_alloc_sarray(1, 0, 0);
}

LEAN_EXPORT lean_obj_res lean_es256_sign(b_lean_obj_arg d_arr, b_lean_obj_arg x, b_lean_obj_arg y,
                                         b_lean_obj_arg msg_arr, lean_obj_arg w) {
  if (lean_sarray_size(d_arr) != 32 || lean_sarray_size(x) != 32 || lean_sarray_size(y) != 32)
    return es256_empty_io();
  unsigned char pub[65];
  pub[0] = 0x04;
  memcpy(pub + 1, lean_sarray_cptr((lean_object *)x), 32);
  memcpy(pub + 33, lean_sarray_cptr((lean_object *)y), 32);
  BIGNUM *d = BN_bin2bn(lean_sarray_cptr((lean_object *)d_arr), 32, NULL);
  OSSL_PARAM_BLD *bld = OSSL_PARAM_BLD_new();
  OSSL_PARAM *params = NULL;
  EVP_PKEY_CTX *ctx = NULL;
  EVP_PKEY *pkey = NULL;
  EVP_MD_CTX *md = NULL;
  lean_object *out = NULL;
  size_t siglen = 0;
  static const unsigned char empty[1] = {0};
  size_t mlen = lean_sarray_size((lean_object *)msg_arr);
  const unsigned char *mp = mlen ? lean_sarray_cptr((lean_object *)msg_arr) : empty;
  int ok = d != NULL && bld != NULL
    && OSSL_PARAM_BLD_push_utf8_string(bld, OSSL_PKEY_PARAM_GROUP_NAME, "P-256", 0)
    && OSSL_PARAM_BLD_push_BN(bld, OSSL_PKEY_PARAM_PRIV_KEY, d)
    && OSSL_PARAM_BLD_push_octet_string(bld, OSSL_PKEY_PARAM_PUB_KEY, pub, sizeof pub)
    && (params = OSSL_PARAM_BLD_to_param(bld)) != NULL
    && (ctx = EVP_PKEY_CTX_new_from_name(NULL, "EC", NULL)) != NULL
    && EVP_PKEY_fromdata_init(ctx) == 1
    && EVP_PKEY_fromdata(ctx, &pkey, EVP_PKEY_KEYPAIR, params) == 1
    && (md = EVP_MD_CTX_new()) != NULL
    && EVP_DigestSignInit(md, NULL, EVP_sha256(), NULL, pkey) == 1
    && EVP_DigestSign(md, NULL, &siglen, mp, mlen) == 1
    && siglen > 0;
  if (ok) {
    out = lean_alloc_sarray(1, siglen, siglen);
    ok = EVP_DigestSign(md, lean_sarray_cptr(out), &siglen, mp, mlen) == 1;
    if (ok) lean_sarray_set_size(out, siglen); /* DER's length varies; the first call bounds it */
  }
  EVP_MD_CTX_free(md);
  EVP_PKEY_free(pkey);
  EVP_PKEY_CTX_free(ctx);
  OSSL_PARAM_free(params);
  OSSL_PARAM_BLD_free(bld);
  BN_clear_free(d);
  if (!ok) {
    if (out != NULL) lean_dec_ref(out);
    return es256_empty_io();
  }
  return lean_io_result_mk_ok(out);
}

/*
  The ticketed verdicts of `Crypto.Prim.Ticket` (decision #136), NATIVELY:
  OpenSSL's verification of the arguments; the ticket, which a Worker's
  implementation reads instead, is unused here. So a Worker program run by the
  native reference host gets OpenSSL's verdict where the Worker gets
  WebCrypto's.
*/
LEAN_EXPORT uint8_t lean_prim_ticket_rs256(uint64_t ticket, b_lean_obj_arg n_arr,
                                           b_lean_obj_arg e_arr, b_lean_obj_arg msg_arr,
                                           b_lean_obj_arg sig_arr) {
  (void)ticket;
  return lean_rs256_verify(n_arr, e_arr, msg_arr, sig_arr);
}

LEAN_EXPORT uint8_t lean_prim_ticket_es256(uint64_t ticket, b_lean_obj_arg x, b_lean_obj_arg y,
                                           b_lean_obj_arg msg_arr, b_lean_obj_arg rs_arr) {
  (void)ticket;
  return lean_es256_verify(x, y, msg_arr, rs_arr);
}

/* The ticketed digest, natively: OpenSSL's SHA-256 of the
   message; the ticket is unused. */
LEAN_EXPORT lean_obj_res lean_prim_ticket_sha256(uint64_t ticket, b_lean_obj_arg msg_arr) {
  (void)ticket;
  return lean_sha256(msg_arr);
}
