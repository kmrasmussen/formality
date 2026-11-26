// SPDX-FileCopyrightText: 2026 The Formality Project authors
// SPDX-License-Identifier: Apache-2.0

/*
  tls.c -- OpenSSL TLS client binding for Lean 4.

  Design notes for the Lean-side reader:

  * A `TlsConn` on the Lean side is a `lean_external_object` wrapping the
    `conn` struct below. Lean's RC owns it: when the last reference dies,
    `tls_conn_finalize` runs, which shuts down and frees the SSL*, SSL_CTX*
    and the socket fd. So there is no `close` you can forget -- `close` is
    an *optimisation* (release the fd early), not a correctness requirement.

  * Every function returns a Lean `Except TlsError a` VALUE. Nothing here
    ever throws a Lean exception. Errors carry an OpenSSL-derived message.

  * All calls are BLOCKING. The socket is left in blocking mode deliberately:
    it makes SSL_ERROR_WANT_READ/WANT_WRITE essentially unreachable for
    plain read/write (they only arise mid-renegotiation), which keeps this
    binding small and honest. The cost is that the calling OS thread blocks;
    Lean callers must wrap these in `spawnBlocking`.
*/

#include <stdio.h>
#include <stdlib.h>
#include <lean/lean.h>
#include <openssl/ssl.h>
#include <openssl/err.h>
#include <openssl/x509v3.h>
#include <openssl/pem.h>

#include <string.h>
#include <stdlib.h>
#include <unistd.h>
#include <errno.h>
#include <netdb.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <sys/time.h>

/* The host-name check flags, ONCE: the handshake (`tls_connect_impl`) and the
   offline check (`lean_tls_check_host`, run by `hostcheck`) both use this, so
   the test exercises the flags the client sends with.

   * NO_PARTIAL_WILDCARDS: `f*.example.com` matches nothing (RFC 6125 §6.4.3
     permits refusing partial wildcards; we do).
   * NEVER_CHECK_SUBJECT: RFC 9110 §4.3.4, "A reference identity of type CN-ID
     MUST NOT be used by clients." Without it OpenSSL falls back to the
     subject's commonName when a certificate carries no DNS subjectAltName, so
     a certificate whose only claim to `host` is its CN was accepted. Missing
     until 2026-11-07 (found by the RFC 9110 triage, gap 6). */
#define FORMALITY_HOSTFLAGS \
  (X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS | X509_CHECK_FLAG_NEVER_CHECK_SUBJECT)

/* ------------------------------------------------------------- timeouts --

  Until now nothing here bounded a connect, a handshake, a read or a write:
  "no timeouts" was this package's first stated limitation, and it was
  reachable, not theoretical. A TCP peer that accepts a connection and then says nothing --
  a black-holing middlebox, a load balancer with no backend, `nc -l` -- left
  SSL_connect blocked inside read(2) forever. Reproduced directly: a Python
  listener that accepts and never replies made `Tls.connectInsecure` hang past
  every bound we waited (SIGKILL at 25s, exit 124), and it is the same hang
  a client's POST was subject to whenever its remote host stalled.

  The fix is SO_RCVTIMEO / SO_SNDTIMEO on the socket. That was chosen over
  non-blocking sockets + select/poll deliberately:

    * It leaves the socket BLOCKING, so the read/write control flow in
      lean_tls_read / lean_tls_write is untouched. That code handles a
      delicate set of OpenSSL end-of-stream cases (a fix landed there the same
      day) and rewriting it around WANT_READ/WANT_WRITE would put every one of
      those cases back in play.
    * A timeout surfaces as read(2)/write(2) returning -1 with errno
      EAGAIN/EWOULDBLOCK, which OpenSSL reports as SSL_ERROR_SYSCALL with a
      NON-zero errno -- distinct from the errno == 0 "peer vanished" case that
      the read path already treats as EOF. So a timeout becomes an error
      VALUE, and does not get mistaken for a clean end of stream.

  What this does NOT give: a bound on total call duration. SO_RCVTIMEO bounds
  each individual read, so a peer that trickles one byte per interval keeps the
  call alive indefinitely. Bounding the whole operation needs a deadline
  checked across iterations, which needs the non-blocking rewrite above. Stated
  rather than papered over.

  FORMALITY_TLS_TIMEOUT_SECS overrides the default, and 0 disables the timeout
  (restoring the old unbounded behaviour) so the hang is reproducible on
  demand -- a check whose failure mode you cannot reproduce is hard to trust.

  MEASURED, against a Python listener on 127.0.0.1:9999 that accepts a TCP
  connection and then never sends a byte (`lean_exe hangprobe`):

    * timeout DISABLED (FORMALITY_TLS_TIMEOUT_SECS=0): `Tls.connectInsecure`
      never returns. SIGKILL at 10s, exit 137. This is the original defect,
      and keeping the env-var escape hatch means it stays reproducible on
      demand rather than becoming a story about a bug we once had.
    * timeout = 3: returns in 3.03s with
      `TLS handshake failed: SSL_connect to 127.0.0.1:9999` -- an error VALUE,
      exit 0.

  Confirmed separately in a standalone C program replicating this file's exact
  connect setup: SSL_connect returns after the SO_RCVTIMEO interval with
  r=-1, SSL_get_error=SSL_ERROR_WANT_READ(2), errno=EAGAIN(11). That is why
  the read classification MUST test errno before treating WANT_READ as
  end-of-stream: without that test, adding this timeout would have silently
  converted every hang into a truncated body, which is worse than the hang
  because a truncated response still parses. Since 2026-10-20 that test is
  `Tls.ReadModel.classify` in Lean, pinned by `timeout_never_eof`; this file
  only reports errno (and whether it is EAGAIN/EWOULDBLOCK).

  TheoDD-comment-required: not provable -- whether a socket option bounds a
  blocking syscall is a statement about the kernel and OpenSSL, both outside
  Lean's logic. Covered by `hangprobe` run in BOTH directions (disabled ->
  hangs, enabled -> bounded error value), which is the mutation test for this
  gate: the check is only meaningful because the disabled run still hangs.
*/
#define TLS_DEFAULT_TIMEOUT_SECS 30

static int tls_timeout_secs(void) {
  const char *e = getenv("FORMALITY_TLS_TIMEOUT_SECS");
  if (e == NULL || e[0] == '\0') return TLS_DEFAULT_TIMEOUT_SECS;
  long v = strtol(e, NULL, 10);
  if (v < 0) return TLS_DEFAULT_TIMEOUT_SECS;
  return (int)v;
}

/* Apply the receive/send timeout to a connected socket. Best effort: a
   platform refusing the option should not stop the connection, it just leaves
   the old unbounded behaviour on that platform. */
static void tls_set_socket_timeout(int fd) {
  int secs = tls_timeout_secs();
  if (secs <= 0) return;            /* explicitly disabled */
  struct timeval tv;
  tv.tv_sec = secs;
  tv.tv_usec = 0;
  setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
  setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));
}

/* ---------------------------------------------------------------- state -- */

typedef struct {
  SSL_CTX *ctx;
  SSL     *ssl;
  int      fd;
  int      closed;   /* 1 once we've torn down; guards double-free */
} conn;

static lean_external_class *g_conn_class = NULL;

static void tls_conn_teardown(conn *c) {
  if (c->closed) return;
  c->closed = 1;
  if (c->ssl) {
    /* Best-effort close_notify. We do not care about the result: the peer
       may already be gone, and a failed shutdown must not become an error. */
    SSL_shutdown(c->ssl);
    SSL_free(c->ssl);          /* also frees the BIO and thus does not close fd */
    c->ssl = NULL;
  }
  if (c->ctx) { SSL_CTX_free(c->ctx); c->ctx = NULL; }
  if (c->fd >= 0) { close(c->fd); c->fd = -1; }
}

/* Runs when Lean's refcount on the TlsConn hits zero. */
static void tls_conn_finalize(void *p) {
  conn *c = (conn *)p;
  tls_conn_teardown(c);
  free(c);
}

/* TlsConn holds no nested Lean objects, so there is nothing to traverse. */
static void tls_conn_foreach(void *p, b_lean_obj_arg f) {
  (void)p; (void)f;
}

static void ensure_class(void) {
  if (g_conn_class == NULL)
    g_conn_class = lean_register_external_class(tls_conn_finalize, tls_conn_foreach);
}

static inline conn *of_lean(b_lean_obj_arg o) {
  return (conn *)lean_get_external_data(o);
}

/* ---------------------------------------------------------------- errors -- */

/* TlsError constructor tags -- must match the Lean inductive's order:
     0 resolve, 1 connect, 2 handshake, 3 certificate, 4 io, 5 closed, 6 internal
   Every case but `certificate` carries one String; `certificate` carries a
   `Tls.CertFailure` (`mk_cert_error`), never a String -- `mk_err` refuses it. */
enum { E_RESOLVE = 0, E_CONNECT, E_HANDSHAKE, E_CERTIFICATE, E_IO, E_CLOSED, E_INTERNAL };

/* `Tls.CertFailure` constructor tags (ServerIdentity.lean):
     0 noTrustStore (detail : String)
     1 rejected (code : Nat) (detail : String) -- both object fields, in order */
enum { CF_NO_TRUST_STORE = 0, CF_REJECTED = 1 };

/* `ServerName.kindByte`, the identity kind Lean decided (ServerIdentity.lean). */
enum { ID_DNS = 0, ID_IP = 1 };

/* Build `TlsError.<tag> msg` for every tag but certificate. */
static lean_obj_res mk_err(int tag, const char *msg) {
  if (tag == E_CERTIFICATE) tag = E_INTERNAL;   /* its payload is not a String */
  lean_object *e = lean_alloc_ctor(tag, 1, 0);
  lean_ctor_set(e, 0, lean_mk_string(msg == NULL ? "" : msg));
  return e;
}

/* `Except.error e` is ctor 0 (one field); `Except.ok a` is ctor 1. */
static lean_obj_res mk_error(int tag, const char *msg) {
  lean_object *r = lean_alloc_ctor(0, 1, 0);
  lean_ctor_set(r, 0, mk_err(tag, msg));
  return r;
}

/* `Except.error (TlsError.certificate f)`. `code < 0` builds
   `CertFailure.noTrustStore detail`; otherwise `CertFailure.rejected code
   detail`, `code` being SSL_get_verify_result's. The CLASSIFICATION of the
   code is Lean's (`CertProblem.ofVerifyCode`), not this file's.
   `rejected` carries a proof that `code != 0` (X509_V_OK is not a failure);
   the proof is erased, so this file keeps it: `0` is our own misuse, an
   `internal` error, never a certificate failure that says "verified". */
static lean_obj_res mk_cert_error(long code, const char *detail) {
  lean_object *f;
  if (code == 0)
    return mk_error(E_INTERNAL, "certificate failure with X509_V_OK (0)");
  if (code < 0) {
    f = lean_alloc_ctor(CF_NO_TRUST_STORE, 1, 0);
    lean_ctor_set(f, 0, lean_mk_string(detail == NULL ? "" : detail));
  } else {
    f = lean_alloc_ctor(CF_REJECTED, 2, 0);
    lean_ctor_set(f, 0, lean_usize_to_nat((size_t)code));
    lean_ctor_set(f, 1, lean_mk_string(detail == NULL ? "" : detail));
  }
  lean_object *e = lean_alloc_ctor(E_CERTIFICATE, 1, 0);
  lean_ctor_set(e, 0, f);
  lean_object *r = lean_alloc_ctor(0, 1, 0);
  lean_ctor_set(r, 0, e);
  return r;
}

static lean_obj_res mk_ok(lean_obj_arg v) {
  lean_object *r = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(r, 0, v);
  return r;
}

/* These functions are declared `IO (Except TlsError a)` on the Lean side, so
   the Except value must be wrapped in an IO result. The IO layer NEVER carries
   an error: every failure is an `Except.error` payload, per the house rule
   that errors are values. */
static inline lean_obj_res io_ok(lean_obj_arg except_val) {
  return lean_io_result_mk_ok(except_val);
}

/* Drain OpenSSL's error queue into `buf` as "e1; e2; ...", empty if the
   queue was empty. Shared by `mk_ssl_error` and `lean_tls_read`, which
   reports the text as a raw fact rather than wrapping it in an error. */
static void drain_err_queue(char *buf, size_t cap) {
  size_t n = 0;
  buf[0] = '\0';
  unsigned long e;
  while ((e = ERR_get_error()) != 0 && n + 128 < cap) {
    char sb[256];
    ERR_error_string_n(e, sb, sizeof(sb));
    n += snprintf(buf + n, cap - n, "%s%s", n ? "; " : "", sb);
  }
}

/* Drain OpenSSL's error queue into a readable string.
   Prefixed by `ctx` so the caller knows which step failed.

   Returns a BARE `Except.error` value, exactly like `mk_error`, so that every
   call site wraps it in `io_ok` exactly once.

   It did not always. This function used to `return io_ok(mk_error(...))`
   itself while all eight of its call sites ALSO wrapped it -- `return
   io_ok(mk_ssl_error(...))` -- producing an IO result nested inside an IO
   result. Lean then read the outer ctor's field as an `Except` when it was an
   `IO`, and the process segfaulted.

   The reason it survived so long is that every one of those paths is an
   OpenSSL failure that a working network never reaches: SSL_CTX_new failing,
   SSL_new failing, a handshake breaking for a NON-certificate reason.
   Certificate rejections go through `mk_error` and were exercised constantly;
   these were not exercised at all. Adding the socket timeout made the
   handshake path reachable on demand (a peer that accepts and never speaks) --
   and it crashed on the first run, exit 139.

   TheoDD-comment-required: not provable -- the defect is a mismatch between a
   C function's return convention and Lean's runtime object layout, and Lean's
   kernel sees neither side of that boundary. Covered by making the convention
   uniform (`mk_error` and `mk_ssl_error` now both return a bare Except, so the
   two cannot be confused at a call site) and by `hangprobe`, which exercises
   the handshake-failure path that no other check reached. */
static lean_obj_res mk_ssl_error(int tag, const char *ctx) {
  char q[896];
  drain_err_queue(q, sizeof(q));
  char buf[1024];
  snprintf(buf, sizeof(buf), "%s%s%s", ctx, q[0] ? ": " : "", q);
  return mk_error(tag, buf);   /* bare Except; the caller wraps it once */
}

/* --------------------------------------------------------------- connect -- */

/* TCP connect to host:port, returning fd or -1 (msg filled in). */
static int tcp_connect(const char *host, const char *port, int numeric, char *msg, size_t msglen) {
  struct addrinfo hints, *res = NULL, *ai;
  memset(&hints, 0, sizeof(hints));
  hints.ai_family   = AF_UNSPEC;      /* v4 or v6 */
  hints.ai_socktype = SOCK_STREAM;
  /* `numeric`: `host` is an address literal the caller already resolved and
     vetted (`lean_tls_connect_pinned`). AI_NUMERICHOST makes getaddrinfo
     refuse to consult DNS at all, so the address dialled is exactly the one
     the Lean-side policy accepted -- no second lookup to rebind. */
  if (numeric) hints.ai_flags = AI_NUMERICHOST;

  int gai = getaddrinfo(host, port, &hints, &res);
  if (gai != 0) {
    snprintf(msg, msglen, "%s:%s: %s", host, port, gai_strerror(gai));
    return -2;                        /* -2 distinguishes resolve from connect */
  }

  int fd = -1;
  for (ai = res; ai != NULL; ai = ai->ai_next) {
    fd = socket(ai->ai_family, ai->ai_socktype, ai->ai_protocol);
    if (fd < 0) continue;
    if (connect(fd, ai->ai_addr, ai->ai_addrlen) == 0) break;
    close(fd);
    fd = -1;
  }
  if (fd < 0) snprintf(msg, msglen, "%s:%s: %s", host, port, strerror(errno));
  freeaddrinfo(res);
  return fd;
}

/*
  lean_tls_connect : String -> UInt8 -> String -> String -> UInt8
                     -> IO (Except TlsError TlsConn)

  (dial, kind, identity, port, verify). `kind` and `identity` are Lean's
  `ServerName.kindByte` and `ServerName.identity`: this file does not decide
  what the host is. `verify` is 1 for the safe path and 0 ONLY for
  `connectInsecure`.

  Certificate verification, when verify == 1, requires all of:
    (a) a trust store           -- SSL_CTX_set_default_verify_paths, plus an
                                   explicit CA file/dir from the environment,
                                   because on NixOS the compiled-in OpenSSL
                                   default dir is usually empty;
    (b) SSL_VERIFY_PEER         -- actually fail the handshake on a bad chain;
    (c) the reference identity  -- X509_VERIFY_PARAM_set1_host (a DNS-ID) or
                                   X509_VERIFY_PARAM_set1_ip_asc (an IP-ID), as
                                   Lean's `kind` says. Without this, ANY valid
                                   cert from ANY host is accepted;
    (d) SSL_set_tlsext_host_name -- SNI, for a DNS name only (RFC 6066 §3), so
                                   the server picks the right cert.
  (a)-(d) are all necessary. Dropping any one of them yields a binding that
  looks secure and is not.
*/
/* The handshake, shared by both entry points. `dial` is what the TCP
   connection goes to; `host` is the reference identity (Lean's
   `ServerName.identity`) and `kind` what it is (`ServerName.kindByte`):
   ID_DNS -- SNI carries it and the certificate must hold it as a DNS-ID;
   ID_IP  -- no SNI, and the certificate must hold it as an iPAddress SAN.
   For `lean_tls_connect` `dial` is the host as written; for
   `lean_tls_connect_pinned` a vetted numeric address. */
static lean_obj_res tls_connect_impl(const char *dial, int numeric, uint8_t kind,
                                     const char *host, const char *port, uint8_t verify) {
  ensure_class();

  char msg[512];
  int fd = tcp_connect(dial, port, numeric, msg, sizeof(msg));
  if (fd == -2) return io_ok(mk_error(E_RESOLVE, msg));
  if (fd < 0)   return io_ok(mk_error(E_CONNECT, msg));

  /* Bound every subsequent read/write on this socket, the handshake included.
     Without this, a peer that accepts and then goes silent blocks the calling
     thread forever. See the timeouts block at the top of this file. */
  tls_set_socket_timeout(fd);

  SSL_CTX *ctx = SSL_CTX_new(TLS_client_method());
  if (ctx == NULL) { close(fd); return io_ok(mk_ssl_error(E_INTERNAL, "SSL_CTX_new")); }

  /* Refuse the obsolete protocol versions outright. */
  SSL_CTX_set_min_proto_version(ctx, TLS1_2_VERSION);

  if (verify) {
    /* (a) trust store. Default paths first... */
    int have_store = SSL_CTX_set_default_verify_paths(ctx);

    /* ...then the Nix/NixOS-specific locations, taken from the environment
       rather than hardcoded to a /nix/store path (which would rot). */
    const char *ca_file = getenv("SSL_CERT_FILE");
    if (ca_file == NULL || ca_file[0] == '\0') ca_file = getenv("NIX_SSL_CERT_FILE");
    const char *ca_dir  = getenv("SSL_CERT_DIR");

    if ((ca_file && ca_file[0]) || (ca_dir && ca_dir[0])) {
      if (SSL_CTX_load_verify_locations(ctx,
            (ca_file && ca_file[0]) ? ca_file : NULL,
            (ca_dir  && ca_dir[0])  ? ca_dir  : NULL) == 1)
        have_store = 1;
    }

    /* Last resort: the conventional NixOS system bundle. Still not a
       /nix/store path -- /etc/ssl/certs is a stable symlink on NixOS. */
    if (!have_store)
      have_store = SSL_CTX_load_verify_locations(ctx, "/etc/ssl/certs/ca-certificates.crt", NULL);
    if (!have_store)
      have_store = SSL_CTX_load_verify_locations(ctx, NULL, "/etc/ssl/certs");

    if (!have_store) {
      /* Fail LOUDLY rather than silently connecting without a trust anchor. */
      SSL_CTX_free(ctx); close(fd);
      return io_ok(mk_cert_error(-1,
        "no CA trust store found (tried default paths, $SSL_CERT_FILE, "
        "$NIX_SSL_CERT_FILE, $SSL_CERT_DIR, /etc/ssl/certs); refusing to "
        "connect without one"));
    }

    /* (b) actually enforce it. */
    SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, NULL);
    SSL_CTX_set_verify_depth(ctx, 16);
  }

  SSL *ssl = SSL_new(ctx);
  if (ssl == NULL) { SSL_CTX_free(ctx); close(fd); return io_ok(mk_ssl_error(E_INTERNAL, "SSL_new")); }

  if (SSL_set_fd(ssl, fd) != 1) {
    SSL_free(ssl); SSL_CTX_free(ctx); close(fd);
    return io_ok(mk_ssl_error(E_INTERNAL, "SSL_set_fd"));
  }

  if (kind != ID_DNS && kind != ID_IP) {
    SSL_free(ssl); SSL_CTX_free(ctx); close(fd);
    return io_ok(mk_error(E_INTERNAL, "identity kind is neither DNS nor IP"));
  }

  /* (d) SNI, for a DNS name only. RFC 6066 §3: "Literal IPv4 and IPv6
     addresses are not permitted in HostName." This used to be sent for every
     host, under a comment claiming OpenSSL rejects an IP literal here; OpenSSL
     3.6.2 checks only the length, so `https://127.0.0.1/` sent `127.0.0.1`.
     The decision is now Lean's (`ServerName.kindByte`, `sniSpec`); this is
     the branch on its byte. The length cannot fail for a `DnsName` (at most
     253), but a refusal is an error, never an SNI silently dropped. */
  if (kind == ID_DNS && SSL_set_tlsext_host_name(ssl, host) != 1) {
    SSL_free(ssl); SSL_CTX_free(ctx); close(fd);
    return io_ok(mk_ssl_error(E_INTERNAL, "SSL_set_tlsext_host_name"));
  }

  if (verify) {
    /* (c) the reference identity. This is the step most hand-rolled OpenSSL
       bindings omit, and its absence is invisible in testing because a valid
       cert for *any* host still passes (a)+(b). Set on the SSL's own
       parameters, by kind: not `SSL_set1_host`, whose IP-or-name guess
       (`ossl_a2i_ipadd`) is a second classifier that could disagree with
       Lean's. For an IP-ID the host flags are irrelevant (no wildcards, no
       CN) and are set anyway, so the parameters are the same either way. */
    X509_VERIFY_PARAM *param = SSL_get0_param(ssl);
    X509_VERIFY_PARAM_set_hostflags(param, FORMALITY_HOSTFLAGS);
    int ok = (kind == ID_DNS) ? X509_VERIFY_PARAM_set1_host(param, host, 0)
                              : X509_VERIFY_PARAM_set1_ip_asc(param, host);
    if (ok != 1) {
      SSL_free(ssl); SSL_CTX_free(ctx); close(fd);
      return io_ok(mk_ssl_error(E_INTERNAL, kind == ID_DNS ? "X509_VERIFY_PARAM_set1_host"
                                                         : "X509_VERIFY_PARAM_set1_ip_asc"));
    }
  }

  if (SSL_connect(ssl) != 1) {
    /* Distinguish "chain/name rejected" from "handshake broke otherwise",
       because a caller reacts very differently to the two. */
    long vr = SSL_get_verify_result(ssl);
    lean_obj_res err;
    if (verify && vr != X509_V_OK) {
      char b[512];
      snprintf(b, sizeof(b), "%s: %s", host, X509_verify_cert_error_string(vr));
      err = mk_cert_error(vr, b);
    } else {
      char b[256];
      snprintf(b, sizeof(b), "SSL_connect to %s:%s", host, port);
      err = mk_ssl_error(E_HANDSHAKE, b);
    }
    SSL_free(ssl); SSL_CTX_free(ctx); close(fd);
    return io_ok(err);   /* err is an Except value; wrap it as the IO payload */
  }

  /* Belt and braces: SSL_connect already fails on a bad chain when
     SSL_VERIFY_PEER is set, but re-check so that a future refactor which
     loosens the mode cannot silently produce a trusted-looking connection. */
  if (verify) {
    long vr = SSL_get_verify_result(ssl);
    if (vr != X509_V_OK) {
      char b[512];
      snprintf(b, sizeof(b), "%s: %s", host, X509_verify_cert_error_string(vr));
      SSL_free(ssl); SSL_CTX_free(ctx); close(fd);
      return io_ok(mk_cert_error(vr, b));
    }
  }

  conn *c = (conn *)malloc(sizeof(conn));
  if (c == NULL) {
    SSL_free(ssl); SSL_CTX_free(ctx); close(fd);
    return io_ok(mk_error(E_INTERNAL, "out of memory"));
  }
  c->ctx = ctx; c->ssl = ssl; c->fd = fd; c->closed = 0;

  return io_ok(mk_ok(lean_alloc_external(g_conn_class, c)));
}

LEAN_EXPORT lean_obj_res lean_tls_connect(b_lean_obj_arg dial_obj,
                                          uint8_t kind,
                                          b_lean_obj_arg identity_obj,
                                          b_lean_obj_arg port_obj,
                                          uint8_t verify,
                                          lean_obj_arg /* world */ w) {
  (void)w;
  return tls_connect_impl(lean_string_cstr(dial_obj), 0, kind, lean_string_cstr(identity_obj),
                          lean_string_cstr(port_obj), verify);
}

/*
  lean_tls_connect_pinned : String -> UInt8 -> String -> String -> UInt8
                            -> IO (Except TlsError TlsConn)

  Dial the numeric address `addr` (never resolved: AI_NUMERICHOST), and run
  the handshake for the identity Lean classified -- SNI and certificate name
  verification exactly as `lean_tls_connect` does. This is what a server fetching a
  URL an attacker chose needs (Fetch.lean): resolve once in Lean, vet every
  address against the special-use registry, then connect to a vetted address
  with no second DNS lookup in between for a rebinding attack to win.
*/
LEAN_EXPORT lean_obj_res lean_tls_connect_pinned(b_lean_obj_arg addr_obj,
                                                 uint8_t kind,
                                                 b_lean_obj_arg identity_obj,
                                                 b_lean_obj_arg port_obj,
                                                 uint8_t verify,
                                                 lean_obj_arg /* world */ w) {
  (void)w;
  return tls_connect_impl(lean_string_cstr(addr_obj), 1, kind, lean_string_cstr(identity_obj),
                          lean_string_cstr(port_obj), verify);
}

/* ------------------------------------------------------------- write/read -- */

/*
  lean_tls_write : TlsConn -> ByteArray -> IO (Except TlsError Unit)

  Loops until the WHOLE buffer is written. SSL_write on a blocking socket
  either writes everything or fails, but that is a guarantee of
  SSL_MODE_AUTO_RETRY-ish behaviour we would rather not rely on, so the
  loop is explicit: partial writes are handled, not assumed away.
*/
LEAN_EXPORT lean_obj_res lean_tls_write(b_lean_obj_arg conn_obj,
                                        b_lean_obj_arg bytes,
                                        lean_obj_arg w) {
  (void)w;
  conn *c = of_lean(conn_obj);
  if (c->closed || c->ssl == NULL)
    return io_ok(mk_error(E_CLOSED, "write on a closed connection"));

  const uint8_t *data = lean_sarray_cptr((lean_object *)bytes);
  size_t total = lean_sarray_size((lean_object *)bytes);
  size_t sent = 0;

  while (sent < total) {
    ERR_clear_error();
    int n = SSL_write(c->ssl, data + sent, (int)(total - sent));
    if (n > 0) { sent += (size_t)n; continue; }

    int err = SSL_get_error(c->ssl, n);

    /* Same hazard as in the read path, in a worse shape: this loop `continue`s
       on WANT_WRITE/WANT_READ, so with SO_SNDTIMEO in place a stalled peer
       would spin here burning CPU forever instead of blocking. errno tells a
       timeout (EAGAIN/EWOULDBLOCK) apart from a renegotiation, so a timeout
       leaves the loop as an error value. */
    if ((err == SSL_ERROR_WANT_WRITE || err == SSL_ERROR_WANT_READ ||
         err == SSL_ERROR_SYSCALL) &&
        (errno == EAGAIN || errno == EWOULDBLOCK)) {
      char b[256];
      snprintf(b, sizeof(b), "write timed out after %ds (FORMALITY_TLS_TIMEOUT_SECS)",
               tls_timeout_secs());
      return io_ok(mk_error(E_IO, b));
    }

    if (err == SSL_ERROR_WANT_WRITE || err == SSL_ERROR_WANT_READ)
      continue;   /* blocking socket: can still occur during renegotiation */
    if (err == SSL_ERROR_ZERO_RETURN)
      return io_ok(mk_error(E_CLOSED, "peer closed the connection during write"));
    if (err == SSL_ERROR_SYSCALL) {
      char b[256];
      snprintf(b, sizeof(b), "write failed: %s",
               errno ? strerror(errno) : "connection closed by peer");
      return io_ok(mk_error(E_IO, b));
    }
    return io_ok(mk_ssl_error(E_IO, "SSL_write"));
  }

  return io_ok(mk_ok(lean_box(0)));   /* Unit */
}

/*
  lean_tls_read : TlsConn -> USize -> IO (Except TlsError RawRead)

  ONE SSL_read, up to `max` bytes, REPORTED and NOT INTERPRETED.

  This function used to decide how the read ended: six branches mapping
  (SSL_get_error, errno) to "data", "end of stream", "timeout" or "error".
  Those branches carried the hardest-won knowledge in this file -- the Google
  sign-in hang, the OpenSSL 3.x SSL_ERROR_SSL-means-EOF surprise, the timeout
  that must not look like EOF -- and none of it was visible to Lean. Meanwhile
  `ReadModel.lean` held theorems about a Lean `classify` that nothing called,
  and the two had already drifted: the model mapped WANT_READ to end-of-stream
  regardless of errno, which under the model makes a socket timeout a silently
  truncated body.

  Since 2026-10-20 the decision is `Tls.ReadModel.classify`, called by
  `Tls.read` through `Tls.interpretRead`, so the theorems there are about the
  code that runs. The history behind each case lives in `ReadModel.lean`,
  next to the case. This function reports the raw facts and nothing else:

    bytes       the first n bytes read (empty when n <= 0)
    n           SSL_read's return value
    sslError    SSL_get_error(ssl, n)        -- decoded by `SslError.ofCode`
    errno       errno as SSL_read left it    -- 0 when it set none
    wouldBlock  errno == EAGAIN || errno == EWOULDBLOCK
    detail      OpenSSL's error queue, drained, for messages only

  `wouldBlock` is the one fact computed here, and it is a translation, not a
  decision: the numeric values of EAGAIN and EWOULDBLOCK are the platform's
  (11 on Linux, 35 on macOS), and only the C headers know them. Reporting the
  NAME rather than having Lean guess a number is what keeps the Lean side
  portable.

  What remains in C, and why it is not classification:
    * the closed-connection guard -- `c->ssl` is NULL after teardown, so
      calling SSL_read would be a use-after-free, not a decision;
    * the 16 MiB per-call cap -- an allocation bound; a short read is legal,
      so it changes no meaning;
    * `max == 0` is refused as a contract violation: `Tls.read` answers that
      case in Lean and never passes it down.

  The FFI ASSUMPTION, stated here and in `ReadModel.lean` ("The boundary"):
  the RawRead faithfully reports what OpenSSL and the kernel said. Nothing in
  Lean can check that, and no theorem pretends to.
*/

/* `SslError.ofCode` in ReadModel.lean decodes these numbers. They are
   OpenSSL ABI constants, but "the Lean literal equals the C macro" is exactly
   the kind of agreement-by-convention this project refuses -- so the C
   compiler checks it. Change one side without the other and this file stops
   compiling. */
_Static_assert(SSL_ERROR_NONE == 0,        "ReadModel.SslError.ofCode: none");
_Static_assert(SSL_ERROR_SSL == 1,         "ReadModel.SslError.ofCode: ssl");
_Static_assert(SSL_ERROR_WANT_READ == 2,   "ReadModel.SslError.ofCode: wantRead");
_Static_assert(SSL_ERROR_WANT_WRITE == 3,  "ReadModel.SslError.ofCode: wantWrite");
_Static_assert(SSL_ERROR_SYSCALL == 5,     "ReadModel.SslError.ofCode: syscall");
_Static_assert(SSL_ERROR_ZERO_RETURN == 6, "ReadModel.SslError.ofCode: zeroReturn");

/* `Tls.RawRead`: five object fields in declaration order (bytes, n,
   sslError, errno, detail), then one scalar byte (wouldBlock). Lean lays a
   structure out objects-first, scalars after, so the Bool's offset (counted, as
   `lean_ctor_set_uint8` counts it, from the first object field) is
   5 * sizeof(void*). */
static lean_obj_res mk_raw_read(lean_obj_arg bytes, int n, int ssl_err, int err_no,
                                int would_block, const char *detail) {
  lean_object *r = lean_alloc_ctor(0, 5, 1);
  lean_ctor_set(r, 0, bytes);
  lean_ctor_set(r, 1, lean_int_to_int(n));
  lean_ctor_set(r, 2, lean_int_to_int(ssl_err));
  lean_ctor_set(r, 3, lean_int_to_int(err_no));
  lean_ctor_set(r, 4, lean_mk_string(detail));
  lean_ctor_set_uint8(r, 5 * sizeof(void *), (uint8_t)(would_block ? 1 : 0));
  return r;
}

LEAN_EXPORT lean_obj_res lean_tls_read(b_lean_obj_arg conn_obj,
                                       size_t max,
                                       lean_obj_arg w) {
  (void)w;
  conn *c = of_lean(conn_obj);
  if (c->closed || c->ssl == NULL)
    return io_ok(mk_error(E_CLOSED, "read on a closed connection"));
  if (max == 0)
    return io_ok(mk_error(E_INTERNAL, "lean_tls_read called with max = 0 "
                                      "(Tls.read answers that case in Lean)"));
  if (max > (1u << 24)) max = (1u << 24);   /* 16 MiB cap per call */

  lean_object *arr = lean_alloc_sarray(1, 0, max);
  uint8_t *out = lean_sarray_cptr(arr);

  ERR_clear_error();
  /* errno is only meaningful if something set it. OpenSSL's socket BIO
     clears it before read(2), but a failure that makes no syscall (a bad
     record already in OpenSSL's buffer) would otherwise report whatever an
     earlier, unrelated call on this OS thread left behind -- and errno is
     what separates "peer gone" from "error" from "timeout". */
  errno = 0;
  int n = SSL_read(c->ssl, out, (int)max);
  int err_no = errno;                      /* captured before anything else */
  int ssl_err = SSL_get_error(c->ssl, n);
  int would_block = (err_no == EAGAIN || err_no == EWOULDBLOCK);

  char detail[1024];
  detail[0] = '\0';
  if (n > 0) {
    lean_sarray_set_size(arr, (size_t)n);
  } else {
    lean_sarray_set_size(arr, 0);
    drain_err_queue(detail, sizeof(detail));
  }
  return io_ok(mk_ok(mk_raw_read(arr, n, ssl_err, err_no, would_block, detail)));
}

/*
  lean_tls_close : TlsConn -> IO Unit

  Idempotent, and NOT required for correctness -- the finalizer does the
  same work when Lean's refcount drops. Calling it just releases the fd
  sooner. After close, read/write return `TlsError.closed`; they do not
  crash and they do not touch freed memory.
*/
LEAN_EXPORT lean_obj_res lean_tls_close(b_lean_obj_arg conn_obj, lean_obj_arg w) {
  (void)w;
  tls_conn_teardown(of_lean(conn_obj));
  return lean_io_result_mk_ok(lean_box(0));
}

/* Peer certificate subject, for demos and logging. Empty if none. */
LEAN_EXPORT lean_obj_res lean_tls_peer_subject(b_lean_obj_arg conn_obj, lean_obj_arg w) {
  (void)w;
  conn *c = of_lean(conn_obj);
  if (c->closed || c->ssl == NULL) return lean_io_result_mk_ok(lean_mk_string(""));
  X509 *cert = SSL_get1_peer_certificate(c->ssl);
  if (cert == NULL) return lean_io_result_mk_ok(lean_mk_string(""));
  char buf[512];
  X509_NAME_oneline(X509_get_subject_name(cert), buf, sizeof(buf));
  X509_free(cert);
  return lean_io_result_mk_ok(lean_mk_string(buf));
}

/* Negotiated protocol version, e.g. "TLSv1.3". */
LEAN_EXPORT lean_obj_res lean_tls_version(b_lean_obj_arg conn_obj, lean_obj_arg w) {
  (void)w;
  conn *c = of_lean(conn_obj);
  if (c->closed || c->ssl == NULL) return lean_io_result_mk_ok(lean_mk_string(""));
  return lean_io_result_mk_ok(lean_mk_string(SSL_get_version(c->ssl)));
}

/*
  lean_tls_check_host : @& String -> @& String -> IO UInt8

  Whether the PEM certificate `pem` names `host`, under OpenSSL's
  `X509_check_host` with `FORMALITY_HOSTFLAGS` -- the same check
  `SSL_set1_host` makes during a verifying handshake. 1: it does; 0: it does
  not; 2: `pem` is not a certificate. No chain, no dates: the name check only,
  offline, which is what makes it a gate-safe test of the flags.
*/
LEAN_EXPORT lean_obj_res lean_tls_check_host(b_lean_obj_arg pem_obj, b_lean_obj_arg host_obj,
                                             lean_obj_arg w) {
  (void)w;
  const char *pem = lean_string_cstr(pem_obj);
  const char *host = lean_string_cstr(host_obj);
  BIO *bio = BIO_new_mem_buf(pem, -1);
  if (bio == NULL) return lean_io_result_mk_ok(lean_box(2));
  X509 *cert = PEM_read_bio_X509(bio, NULL, NULL, NULL);
  BIO_free(bio);
  if (cert == NULL) return lean_io_result_mk_ok(lean_box(2));
  int r = X509_check_host(cert, host, 0, FORMALITY_HOSTFLAGS, NULL);
  X509_free(cert);
  return lean_io_result_mk_ok(lean_box(r == 1 ? 1 : (r == 0 ? 0 : 2)));
}
