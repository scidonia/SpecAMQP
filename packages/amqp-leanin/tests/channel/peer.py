#!/usr/bin/env python3
"""Independent loopback TLS peer for the AmqpLeanIn.Channel contracts.

The compiled Lean caller owns every assertion; this peer only performs an
independent TLS end and reports what it observed, one line per observation on
stdout, flushed immediately. Each report is either a fixed line or a line
whose payload is the exact bytes parsed or sent, rendered as lowercase hex.

Modes:
  tls-exchange CERT KEY         TLS server on loopback: read PAYLOAD_A, send
                                PAYLOAD_B, report REQUEST/RESPONSE
  tls-client-exchange PORT CA   TLS client to 127.0.0.1 PORT: verify with CA
                                (hostname localhost), send PAYLOAD_A, read
                                PAYLOAD_B, report SENT/RECEIVED
  tls-handshake CERT KEY        TLS server reporting HANDSHAKE ok/fail
  tls-abrupt PORT CA            TLS client to 127.0.0.1 PORT: verify with CA,
                                send TRUNC_PREFIX, then close raw TCP without
                                close_notify
  tls-truncate CERT KEY         TLS server: send TRUNC_PREFIX, then close raw
                                TCP without close_notify
  tls-withhold CERT KEY         TLS server: after handshake, send no
                                application byte; stdin CHECK_OPEN sends a
                                fixed post-deadline probe and reports OPEN
                                ok/fail; stdin RELEASE reports how the caller's
                                connection ends
  tls-hello-gate CERT KEY       TLS server that reports CLIENT_HELLO once the
                                complete ClientHello record has arrived and
                                withholds its handshake flight until stdin
                                RELEASE; after handshake it reads PAYLOAD_B,
                                reports REQUEST, observes the caller's
                                close_notify (CLOSE clean), then answers with
                                its own close_notify

Only loopback addresses are bound or dialled. Socket timeouts bound accept and
teardown; no assertion depends on elapsed time, and no certificate is generated
here. Both payloads are fixed here and in Driver.lean.
"""

import socket
import ssl
import sys

PAYLOAD_A_SIZE = 70000
PAYLOAD_A = bytes(((i * 37) + 11) & 0xFF for i in range(PAYLOAD_A_SIZE))
PAYLOAD_B_SIZE = 33333
PAYLOAD_B = bytes(((i * 53) + 7) & 0xFF for i in range(PAYLOAD_B_SIZE))
TRUNC_PREFIX_SIZE = 64
TRUNC_PREFIX = bytes(((i * 19) + 5) & 0xFF for i in range(TRUNC_PREFIX_SIZE))
POST_DEADLINE_PROBE = b"post-deadline-probe"

ACCEPT_TIMEOUT = 20.0
SOCKET_TIMEOUT = 15.0
HELLO_PEEK_TIMEOUT = 20.0


def note(line):
    print(line, flush=True)


def recv_exact(stream, count):
    data = b""
    while len(data) < count:
        chunk = stream.recv(count - len(data))
        if not chunk:
            return None
        data += chunk
    return data


def listen_v4():
    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.bind(("127.0.0.1", 0))
    srv.listen(4)
    return srv, srv.getsockname()[1]


def accept_one(srv):
    srv.settimeout(ACCEPT_TIMEOUT)
    try:
        conn, _ = srv.accept()
    except socket.timeout:
        srv.close()
        return None
    return conn


def server_context(cert_file, key_file):
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    ctx.load_cert_chain(cert_file, key_file)
    ctx.minimum_version = ssl.TLSVersion.TLSv1_2
    return ctx


def client_context(ca_file):
    ctx = ssl.create_default_context(cafile=ca_file)
    ctx.check_hostname = True
    ctx.verify_mode = ssl.CERT_REQUIRED
    return ctx


def close_quietly(*objs):
    for obj in objs:
        if obj is None:
            continue
        try:
            obj.close()
        except OSError:
            pass


def tls_exchange(cert_file, key_file):
    srv, port = listen_v4()
    note(f"READY {port}")
    conn = accept_one(srv)
    if conn is None:
        note("ERROR accept")
        return
    conn.settimeout(SOCKET_TIMEOUT)
    stream = None
    try:
        stream = server_context(cert_file, key_file).wrap_socket(
            conn, server_side=True)
    except Exception as exc:
        note(f"ERROR handshake {type(exc).__name__}")
        close_quietly(conn, srv)
        return
    note("HANDSHAKE ok")
    stream.settimeout(SOCKET_TIMEOUT)
    try:
        request = recv_exact(stream, PAYLOAD_A_SIZE)
        if request is None:
            note("ERROR request absent")
            close_quietly(stream, srv)
            return
        note(f"REQUEST {request.hex()}")
        stream.sendall(PAYLOAD_B)
        note(f"RESPONSE {PAYLOAD_B.hex()}")
        # Hold the connection for the caller's own close/teardown; the outcome
        # of the caller's later teardown is not this mode's report.
        try:
            while True:
                chunk = stream.recv(4096)
                if not chunk:
                    break
        except Exception:
            pass
    except Exception as exc:
        note(f"ERROR exchange {type(exc).__name__}")
    finally:
        close_quietly(stream, srv)


def tls_client_exchange(port, ca_file):
    raw = None
    stream = None
    try:
        raw = socket.create_connection(("127.0.0.1", port),
                                       timeout=SOCKET_TIMEOUT)
        raw.settimeout(SOCKET_TIMEOUT)
        stream = client_context(ca_file).wrap_socket(
            raw, server_hostname="localhost")
    except Exception as exc:
        note(f"ERROR handshake {type(exc).__name__}")
        close_quietly(raw, stream)
        return
    note("HANDSHAKE ok")
    stream.settimeout(SOCKET_TIMEOUT)
    try:
        stream.sendall(PAYLOAD_A)
        note(f"SENT {PAYLOAD_A.hex()}")
        response = recv_exact(stream, PAYLOAD_B_SIZE)
        if response is None:
            note("ERROR response absent")
        else:
            note(f"RECEIVED {response.hex()}")
    except Exception as exc:
        note(f"ERROR exchange {type(exc).__name__}")
    finally:
        close_quietly(stream, raw)


def tls_handshake(cert_file, key_file):
    srv, port = listen_v4()
    note(f"READY {port}")
    conn = accept_one(srv)
    if conn is None:
        note("ERROR accept")
        return
    conn.settimeout(SOCKET_TIMEOUT)
    stream = None
    try:
        stream = server_context(cert_file, key_file).wrap_socket(
            conn, server_side=True)
    except Exception as exc:
        note("HANDSHAKE fail")
        close_quietly(conn, srv)
        return
    note("HANDSHAKE ok")
    stream.settimeout(SOCKET_TIMEOUT)
    try:
        while True:
            chunk = stream.recv(4096)
            if not chunk:
                break
    except Exception:
        pass
    finally:
        close_quietly(stream, srv)


def tls_abrupt(port, ca_file):
    raw = None
    stream = None
    try:
        raw = socket.create_connection(("127.0.0.1", port),
                                       timeout=SOCKET_TIMEOUT)
        raw.settimeout(SOCKET_TIMEOUT)
        stream = client_context(ca_file).wrap_socket(
            raw, server_hostname="localhost")
    except Exception as exc:
        note(f"ERROR handshake {type(exc).__name__}")
        close_quietly(raw, stream)
        return
    note("HANDSHAKE ok")
    stream.settimeout(SOCKET_TIMEOUT)
    try:
        stream.sendall(TRUNC_PREFIX)
        note(f"PREFIX {TRUNC_PREFIX.hex()}")
        raw2 = socket.socket(fileno=stream.detach())
        raw2.close()
        note(f"ABRUPT {TRUNC_PREFIX_SIZE}")
    except Exception as exc:
        note(f"ERROR abrupt {type(exc).__name__}")
        close_quietly(stream, raw)


def tls_truncate(cert_file, key_file):
    srv, port = listen_v4()
    note(f"READY {port}")
    conn = accept_one(srv)
    if conn is None:
        note("ERROR accept")
        return
    conn.settimeout(SOCKET_TIMEOUT)
    stream = None
    try:
        stream = server_context(cert_file, key_file).wrap_socket(
            conn, server_side=True)
    except Exception as exc:
        note(f"ERROR handshake {type(exc).__name__}")
        close_quietly(conn, srv)
        return
    note("HANDSHAKE ok")
    stream.settimeout(SOCKET_TIMEOUT)
    try:
        stream.sendall(TRUNC_PREFIX)
        note(f"PREFIX {TRUNC_PREFIX.hex()}")
        raw = socket.socket(fileno=stream.detach())
        raw.close()
        srv.close()
        note(f"ABRUPT {TRUNC_PREFIX_SIZE}")
    except Exception as exc:
        note(f"ERROR truncate {type(exc).__name__}")
        close_quietly(stream, srv)


def tls_withhold(cert_file, key_file):
    srv, port = listen_v4()
    note(f"READY {port}")
    conn = accept_one(srv)
    if conn is None:
        note("ERROR accept")
        return
    conn.settimeout(SOCKET_TIMEOUT)
    stream = None
    try:
        stream = server_context(cert_file, key_file).wrap_socket(
            conn, server_side=True, suppress_ragged_eofs=False)
    except Exception as exc:
        note(f"ERROR handshake {type(exc).__name__}")
        close_quietly(conn, srv)
        return
    note("HANDSHAKE ok")
    stream.settimeout(SOCKET_TIMEOUT)
    try:
        while True:
            line = sys.stdin.readline()
            if not line:
                note("ERROR stdin closed")
                break
            command = line.strip()
            if command == "CHECK_OPEN":
                try:
                    stream.sendall(POST_DEADLINE_PROBE)
                    note("OPEN ok")
                except Exception as exc:
                    note(f"OPEN fail:{type(exc).__name__}")
            elif command == "RELEASE":
                try:
                    while True:
                        chunk = stream.recv(4096)
                        if not chunk:
                            note("CLOSED clean")
                            break
                except ssl.SSLEOFError:
                    note("CLOSED abrupt")
                except socket.timeout:
                    note("CLOSED timeout")
                except OSError as exc:
                    note(f"CLOSED error:{type(exc).__name__}")
                break
            elif command == "DONE":
                break
            else:
                note(f"ERROR command {command}")
    finally:
        close_quietly(stream, srv)


def recv_peek_waited(conn, count):
    """Wait for `count` bytes without consuming them (one MSG_PEEK call)."""
    while True:
        chunk = conn.recv(count, socket.MSG_PEEK | socket.MSG_WAITALL)
        if not chunk:
            return None
        if len(chunk) >= count:
            return chunk[:count]


def tls_hello_gate(cert_file, key_file):
    srv, port = listen_v4()
    note(f"READY {port}")
    conn = accept_one(srv)
    if conn is None:
        note("ERROR accept")
        return
    conn.settimeout(HELLO_PEEK_TIMEOUT)
    try:
        header = recv_peek_waited(conn, 5)
    except OSError as exc:
        note(f"ERROR clienthello {type(exc).__name__}")
        close_quietly(conn, srv)
        return
    if header is None or header[0] != 0x16:
        note("ERROR clienthello absent")
        close_quietly(conn, srv)
        return
    record_len = int.from_bytes(header[3:5], "big")
    try:
        hello = recv_peek_waited(conn, 5 + record_len)
    except OSError as exc:
        note(f"ERROR clienthello {type(exc).__name__}")
        close_quietly(conn, srv)
        return
    if hello is None:
        note("ERROR clienthello absent")
        close_quietly(conn, srv)
        return
    note("CLIENT_HELLO")
    line = sys.stdin.readline()
    if line.strip() != "RELEASE":
        note("ERROR release")
        close_quietly(conn, srv)
        return
    conn.settimeout(SOCKET_TIMEOUT)
    stream = None
    try:
        stream = server_context(cert_file, key_file).wrap_socket(
            conn, server_side=True, suppress_ragged_eofs=False)
    except Exception as exc:
        note(f"ERROR handshake {type(exc).__name__}")
        close_quietly(conn, srv)
        return
    note("HANDSHAKE ok")
    stream.settimeout(SOCKET_TIMEOUT)
    try:
        request = recv_exact(stream, PAYLOAD_B_SIZE)
        if request is None:
            note("ERROR request absent")
            close_quietly(stream, srv)
            return
        note(f"REQUEST {request.hex()}")
        try:
            chunk = stream.recv(4096)
            if chunk == b"":
                note("CLOSE clean")
            else:
                note("ERROR unexpected data")
        except ssl.SSLEOFError:
            note("CLOSE abrupt")
        except socket.timeout:
            note("CLOSE timeout")
        except OSError as exc:
            note(f"CLOSE error:{type(exc).__name__}")
    except Exception as exc:
        note(f"ERROR exchange {type(exc).__name__}")
    finally:
        try:
            raw = stream.unwrap()
            raw.close()
        except Exception:
            close_quietly(stream, srv)


def main(argv):
    if len(argv) < 2:
        note("ERROR arguments")
        return 2
    mode = argv[1]
    try:
        if mode == "tls-exchange" and len(argv) == 4:
            tls_exchange(argv[2], argv[3])
        elif mode == "tls-client-exchange" and len(argv) == 4:
            tls_client_exchange(int(argv[2]), argv[3])
        elif mode == "tls-handshake" and len(argv) == 4:
            tls_handshake(argv[2], argv[3])
        elif mode == "tls-abrupt" and len(argv) == 4:
            tls_abrupt(int(argv[2]), argv[3])
        elif mode == "tls-truncate" and len(argv) == 4:
            tls_truncate(argv[2], argv[3])
        elif mode == "tls-withhold" and len(argv) == 4:
            tls_withhold(argv[2], argv[3])
        elif mode == "tls-hello-gate" and len(argv) == 4:
            tls_hello_gate(argv[2], argv[3])
        else:
            note(f"ERROR arguments {mode}")
            return 2
    except Exception as exc:
        note(f"ERROR top {type(exc).__name__}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
