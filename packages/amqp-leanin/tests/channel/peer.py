#!/usr/bin/env python3
"""Independent loopback peer for the Channel contracts.

The compiled caller owns every assertion; this peer only reports what it
observed. Each observation is one line on stdout, flushed immediately:

  READY <port> [addresses]
  CONNECTION accepted | CONNECTION none
  HANDSHAKE ok | HANDSHAKE fail
  REQUEST <hex>          the length-prefixed request's payload, as parsed
  RESPONSE <hex>         the length-prefixed response's payload, as sent
  ABRUPT <length>        underlying TCP closed without TLS close_notify
  EOF
  RCVBUF <n>             the accepted socket's SO_RCVBUF
  SNDCAP <n>             the kernel's send-buffer autotuning cap, read once
                         from the third field of /proc/sys/net/ipv4/tcp_wmem
  PREFIX <hex>           the fixed short prefix read from the stream
  ABORTED                the reset mode's raw socket was closed abortively
  CLIENT_HELLO           the complete TLS ClientHello record has arrived;
                         the server handshake flight is withheld until
                         RELEASE
  CLOSE clean extra=<n>  recv() returned b'': clean TLS EOF; <n> is every
                         application byte read after the request frame
  CLOSE abrupt extra=<n> TLS EOF without the caller's close_notify
  CLOSE error:<Type> extra=<n>
                         any other socket or SSL failure, reported as raised

Modes:
  tls-exchange CERT KEY            verified TLS exchange, one connection
  tls-truncate CERT KEY            send a fixed prefix and close TCP without
                                   TLS close_notify
  tls-close CERT KEY               verified TLS exchange, then report how the
                                   caller's connection terminates and how many
                                   application bytes followed the request frame
  tls-handshake CERT KEY           TLS listener reporting handshake completion
  tls-handshake-localhost CERT KEY TLS listener on every loopback address
                                   the system resolver returns for localhost
  tls-withhold CERT KEY            verified TLS listener that sends nothing
                                   until RELEASE arrives on stdin, then sends
                                   the fixed framed response and closes
  tls-backpressure CERT KEY        verified TLS listener with a constrained
                                   receive window: reads a short prefix, reports
                                   it, stops reading until DRAIN, then reports
                                   how the connection terminates
  tls-reset CERT KEY               verified TLS listener with a constrained
                                   receive window: reports the accepted
                                   socket's SO_RCVBUF and the kernel's
                                   send-buffer cap, reads a short prefix, waits
                                   for ABORT, then closes the raw socket
                                   abortively and reports ABORTED
  tls-hello-gate CERT KEY          verified TLS listener that reports
                                   CLIENT_HELLO and withholds its handshake
                                   flight until RELEASE arrives on stdin
  plain                            plain TCP listener draining one connection

Only loopback addresses are bound. Socket timeouts bound teardown; no
assertion depends on elapsed time, and no certificate is generated here.
"""

import selectors
import socket
import ssl
import struct
import sys

# The caller sends a big-endian 32-bit length followed by this many payload
# bytes; the peer sends the same framing back. Both constants are contract
# inputs, fixed here and in driver.lean.
RESPONSE_PAYLOAD = bytes(((i * 7) + 3) & 0xFF for i in range(32))
TRUNCATION_PREFIX = b"short!!"

ACCEPT_TIMEOUT = 15.0
SOCKET_TIMEOUT = 10.0
TRUNCATION_SOCKET_TIMEOUT = 30.0

# F29/F30's in-flight write boundary: the listener's receive capacity is
# constrained before listen, and the caller's fixed 64 KiB payload cannot drain
# into the kernel after the peer stops reading. This prefix length is fixed
# here and in driver.lean; the peer reports exactly these parsed bytes.
BACKPRESSURE_RCVBUF = 2048
BACKPRESSURE_MAXSEG = 536
BACKPRESSURE_PREFIX_SIZE = 1024

# F37's reset boundary: the accepted stream's receive buffer is constrained
# before listen and the accepted socket's value is reported, so the caller can
# size its write beyond that budget plus the send-buffer cap. The prefix length
# is fixed here and in driver.lean; the timeout only bounds setup and teardown.
RESET_RCVBUF = 2048
RESET_PREFIX_SIZE = 1024
RESET_SOCKET_TIMEOUT = 60.0

# The kernel's send-buffer autotuning cap, reported so the caller never reads
# the filesystem. Its third whitespace-separated field is the maximum bytes the
# kernel will buffer for one socket's sending path.
SNDCAP_PATH = "/proc/sys/net/ipv4/tcp_wmem"


def note(line):
    print(line, flush=True)


def recv_exact(sock, count):
    data = b""
    while len(data) < count:
        chunk = sock.recv(count - len(data))
        if not chunk:
            return None
        data += chunk
    return data


def listen_v4():
    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.bind(("127.0.0.1", 0))
    srv.listen(8)
    return srv, srv.getsockname()[1]


def listen_backpressure():
    """A listener whose accepted stream has a small receive window.

    The limits are installed before `listen` so they apply to the accepted
    connection; the caller's fixed 64 KiB write then fills the sender's buffers
    and stays in flight after the peer stops reading. This is the F29/F30
    backpressure setup, not an assertion about measured capacity.
    """
    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, BACKPRESSURE_RCVBUF)
    srv.setsockopt(socket.IPPROTO_TCP, socket.TCP_MAXSEG, BACKPRESSURE_MAXSEG)
    srv.bind(("127.0.0.1", 0))
    srv.listen(8)
    return srv, srv.getsockname()[1]


def listen_reset():
    """A listener whose accepted stream has F37's constrained receive buffer.

    The receive-buffer limit is installed before `listen` so the accepted
    socket inherits it; the caller validates the value this socket reports.
    """
    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, RESET_RCVBUF)
    srv.bind(("127.0.0.1", 0))
    srv.listen(8)
    return srv, srv.getsockname()[1]


def report_sndcap():
    """Report the kernel's send-buffer autotuning cap once, as `SNDCAP <n>`.

    The third whitespace-separated field of `/proc/sys/net/ipv4/tcp_wmem` is the
    cap the caller sizes its payload against. Reading it here keeps the
    filesystem out of the caller, which only consumes and validates this report.
    A missing file, a short record, or a third field that is not a positive
    integer is reported as `SNDCAP invalid`; the caller treats either as a setup
    failure.
    """
    try:
        with open(SNDCAP_PATH, encoding="ascii") as handle:
            fields = handle.read().split()
        value = int(fields[2])
    except (OSError, IndexError, ValueError):
        note("SNDCAP invalid")
        return
    if value <= 0:
        note("SNDCAP invalid")
        return
    note(f"SNDCAP {value}")


def listen_localhost():
    """Bind every loopback address localhost resolves to, on one port."""
    infos = socket.getaddrinfo("localhost", 0, socket.AF_UNSPEC,
                               socket.SOCK_STREAM, 0, socket.AI_PASSIVE)
    seen = []
    for family, socktype, proto, _name, sockaddr in infos:
        host = sockaddr[0]
        if (family, host) not in seen:
            seen.append((family, host))
    first = None
    port = None
    listeners = []
    hosts = []
    for family, host in seen:
        srv = socket.socket(family, socket.SOCK_STREAM)
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        try:
            srv.bind((host, 0 if port is None else port))
        except OSError:
            srv.close()
            continue
        if port is None:
            port = srv.getsockname()[1]
            first = srv
        srv.listen(8)
        listeners.append(srv)
        hosts.append(host)
    if first is None:
        raise RuntimeError("no loopback address for localhost")
    return listeners, port, hosts


def accept_any(listeners):
    sel = selectors.DefaultSelector()
    for srv in listeners:
        sel.register(srv, selectors.EVENT_READ)
    try:
        events = sel.select(ACCEPT_TIMEOUT)
        if not events:
            return None
        srv = events[0][0].fileobj
        conn, _ = srv.accept()
        return conn
    finally:
        sel.close()


def server_context(cert_file, key_file):
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    ctx.load_cert_chain(cert_file, key_file)
    ctx.minimum_version = ssl.TLSVersion.TLSv1_2
    return ctx


def tls_exchange(cert_file, key_file):
    srv, port = listen_v4()
    note(f"READY {port}")
    srv.settimeout(ACCEPT_TIMEOUT)
    try:
        conn, _ = srv.accept()
    except socket.timeout:
        note("CONNECTION none")
        return
    note("CONNECTION accepted")
    try:
        stream = server_context(cert_file, key_file).wrap_socket(conn, server_side=True)
    except Exception:
        note("HANDSHAKE fail")
        try:
            conn.close()
        except OSError:
            pass
        return
    note("HANDSHAKE ok")
    stream.settimeout(SOCKET_TIMEOUT)
    try:
        head = recv_exact(stream, 4)
        if head is None:
            note("REQUEST absent")
            return
        size = int.from_bytes(head, "big")
        payload = recv_exact(stream, size)
        if payload is None:
            note("REQUEST absent")
            return
        note(f"REQUEST {payload.hex()}")
        stream.sendall(len(RESPONSE_PAYLOAD).to_bytes(4, "big") + RESPONSE_PAYLOAD)
        note(f"RESPONSE {RESPONSE_PAYLOAD.hex()}")
        while True:
            chunk = stream.recv(4096)
            if not chunk:
                break
        note("EOF")
    except Exception:
        pass
    finally:
        try:
            stream.close()
        except OSError:
            pass


def tls_close(cert_file, key_file, sentinel_size=0):
    """Verified TLS exchange, then report how the caller's connection ends.

    After the fixed framed request/response exchange, F27 optionally reads a
    fixed-size pre-close sentinel, adds those bytes to the same `extra` counter
    used for subsequent application data, and acknowledges the parsed sentinel
    and counted size. It then reads application data until the TLS connection
    terminates. Ragged-EOF suppression is disabled, so `recv()` returning b""
    is clean TLS EOF, an `ssl.SSLEOFError` is a transport end without
    `close_notify`, and any other `OSError` is reported separately.
    """
    srv, port = listen_v4()
    note(f"READY {port}")
    srv.settimeout(ACCEPT_TIMEOUT)
    try:
        conn, _ = srv.accept()
    except socket.timeout:
        note("CONNECTION none")
        srv.close()
        return
    note("CONNECTION accepted")
    conn.settimeout(SOCKET_TIMEOUT)
    try:
        stream = server_context(cert_file, key_file).wrap_socket(
            conn, server_side=True, suppress_ragged_eofs=False)
    except Exception:
        note("HANDSHAKE fail")
        try:
            conn.close()
        except OSError:
            pass
        srv.close()
        return
    note("HANDSHAKE ok")
    srv.close()
    stream.settimeout(SOCKET_TIMEOUT)
    extra = 0
    try:
        head = recv_exact(stream, 4)
        if head is None:
            note("REQUEST absent")
        else:
            size = int.from_bytes(head, "big")
            payload = recv_exact(stream, size)
            if payload is None:
                note("REQUEST absent")
            else:
                note(f"REQUEST {payload.hex()}")
                stream.sendall(len(RESPONSE_PAYLOAD).to_bytes(4, "big") + RESPONSE_PAYLOAD)
                note(f"RESPONSE {RESPONSE_PAYLOAD.hex()}")
        if sentinel_size:
            sentinel = b""
            while len(sentinel) < sentinel_size:
                chunk = stream.recv(sentinel_size - len(sentinel))
                if chunk == b"":
                    break
                sentinel += chunk
                extra += len(chunk)
            if len(sentinel) == sentinel_size:
                note(f"SENTINEL {sentinel.hex()} extra={extra}")
            else:
                note(f"SENTINEL partial={sentinel.hex()} extra={extra}")
        while True:
            chunk = stream.recv(4096)
            if chunk == b"":
                note(f"CLOSE clean extra={extra}")
                break
            extra += len(chunk)
    except ssl.SSLEOFError:
        note(f"CLOSE abrupt extra={extra}")
    except OSError as exc:
        note(f"CLOSE error:{type(exc).__name__} extra={extra}")
    finally:
        try:
            stream.close()
        except OSError:
            pass


def tls_truncate(cert_file, key_file):
    srv, port = listen_v4()
    note(f"READY {port}")
    srv.settimeout(ACCEPT_TIMEOUT)
    try:
        conn, _ = srv.accept()
    except socket.timeout:
        note("CONNECTION none")
        srv.close()
        return
    note("CONNECTION accepted")
    conn.settimeout(TRUNCATION_SOCKET_TIMEOUT)
    try:
        stream = server_context(cert_file, key_file).wrap_socket(
            conn, server_side=True)
    except Exception:
        note("HANDSHAKE fail")
        try:
            conn.close()
        except OSError:
            pass
        srv.close()
        return
    note("HANDSHAKE ok")
    try:
        stream.settimeout(TRUNCATION_SOCKET_TIMEOUT)
        stream.sendall(TRUNCATION_PREFIX)
        # Detach before closing so the TLS layer cannot send close_notify.
        raw = socket.socket(fileno=stream.detach())
        raw.close()
    except Exception:
        note("TRUNCATION fail")
        try:
            stream.close()
        except OSError:
            pass
        srv.close()
        return
    srv.close()
    note(f"ABRUPT {len(TRUNCATION_PREFIX)}")


def tls_withhold(cert_file, key_file):
    """Handshake, withhold application bytes, then answer an explicit RELEASE.

    The caller owns the read and every assertion. Until the RELEASE line
    arrives this mode sends nothing, so a pending read stays pending; the
    socket timeout bounds setup and teardown only, and the stdin wait is
    ended by the caller's line or by the caller killing this process.
    """
    srv, port = listen_v4()
    note(f"READY {port}")
    srv.settimeout(ACCEPT_TIMEOUT)
    try:
        conn, _ = srv.accept()
    except socket.timeout:
        note("CONNECTION none")
        srv.close()
        return
    note("CONNECTION accepted")
    conn.settimeout(SOCKET_TIMEOUT)
    try:
        stream = server_context(cert_file, key_file).wrap_socket(
            conn, server_side=True)
    except Exception:
        note("HANDSHAKE fail")
        try:
            conn.close()
        except OSError:
            pass
        srv.close()
        return
    note("HANDSHAKE ok")
    srv.close()
    stream.settimeout(SOCKET_TIMEOUT)
    try:
        line = sys.stdin.readline()
        if line.strip() != "RELEASE":
            note("RELEASE invalid")
        else:
            payload = len(RESPONSE_PAYLOAD).to_bytes(4, "big") + RESPONSE_PAYLOAD
            try:
                stream.sendall(payload)
                sent = len(RESPONSE_PAYLOAD)
            except Exception:
                sent = 0
            note(f"RELEASED {sent}")
    except Exception:
        note("RELEASE fail")
    finally:
        try:
            stream.close()
        except OSError:
            pass
        note("EOF")


def tls_backpressure(cert_file, key_file):
    """Verified TLS with constrained receive capacity, then a terminal report.

    After the handshake the peer reads one short application prefix and
    reports exactly those parsed bytes. It then stops reading until the caller
    writes `DRAIN`, so a caller's fixed 64 KiB write can remain in flight while
    the caller checks its task cell and triggers the interruption. After
    `DRAIN` it reads to the connection's end and reports clean TLS EOF, an
    abrupt transport end, or another socket failure.
    """
    srv, port = listen_backpressure()
    note(f"READY {port}")
    srv.settimeout(ACCEPT_TIMEOUT)
    try:
        conn, _ = srv.accept()
    except socket.timeout:
        note("CONNECTION none")
        srv.close()
        return
    note("CONNECTION accepted")
    conn.settimeout(SOCKET_TIMEOUT)
    try:
        stream = server_context(cert_file, key_file).wrap_socket(
            conn, server_side=True, suppress_ragged_eofs=False)
    except Exception:
        note("HANDSHAKE fail")
        try:
            conn.close()
        except OSError:
            pass
        srv.close()
        return
    note("HANDSHAKE ok")
    srv.close()
    stream.settimeout(SOCKET_TIMEOUT)
    extra = 0
    try:
        prefix = recv_exact(stream, BACKPRESSURE_PREFIX_SIZE)
        if prefix is None:
            note("PREFIX absent")
            return
        note(f"PREFIX {prefix.hex()}")
        line = sys.stdin.readline()
        if line.strip() != "DRAIN":
            note("DRAIN invalid")
        while True:
            chunk = stream.recv(65536)
            if chunk == b"":
                note(f"CLOSE clean extra={extra}")
                break
            extra += len(chunk)
    except (ssl.SSLEOFError, ConnectionResetError):
        note(f"CLOSE abrupt extra={extra}")
    except OSError as exc:
        note(f"CLOSE error:{type(exc).__name__} extra={extra}")
    finally:
        try:
            stream.close()
        except OSError:
            pass


def tls_reset(cert_file, key_file):
    """Verified TLS with a constrained receive buffer, then an abortive reset.

    After the handshake the peer reports the accepted socket's `SO_RCVBUF` and
    the kernel's send-buffer cap (read once, here), reads one fixed short
    application prefix, and reports exactly those parsed bytes. It then sends
    nothing until the caller writes `ABORT`, which it does only while the
    public write is still pending. On `ABORT` the peer detaches TLS, applies
    abortive `SO_LINGER(1, 0)` to the raw socket, and closes it, ending the
    connection with a TCP reset and no `close_notify`; it then reports
    `ABORTED`. The socket timeout bounds setup and teardown only.
    """
    srv, port = listen_reset()
    note(f"READY {port}")
    srv.settimeout(ACCEPT_TIMEOUT)
    try:
        conn, _ = srv.accept()
    except socket.timeout:
        note("CONNECTION none")
        srv.close()
        return
    note("CONNECTION accepted")
    conn.settimeout(RESET_SOCKET_TIMEOUT)
    try:
        stream = server_context(cert_file, key_file).wrap_socket(
            conn, server_side=True, suppress_ragged_eofs=False)
    except Exception:
        note("HANDSHAKE fail")
        try:
            conn.close()
        except OSError:
            pass
        srv.close()
        return
    note("HANDSHAKE ok")
    srv.close()
    stream.settimeout(RESET_SOCKET_TIMEOUT)
    try:
        note(f"RCVBUF {stream.getsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF)}")
        report_sndcap()
        prefix = recv_exact(stream, RESET_PREFIX_SIZE)
    except OSError as exc:
        note(f"PREFIX fail:{type(exc).__name__}")
        try:
            stream.close()
        except OSError:
            pass
        return
    if prefix is None:
        note("PREFIX absent")
        try:
            stream.close()
        except OSError:
            pass
        return
    note(f"PREFIX {prefix.hex()}")
    line = sys.stdin.readline()
    if line.strip() != "ABORT":
        note("ABORT invalid")
        try:
            stream.close()
        except OSError:
            pass
        return
    try:
        raw = socket.socket(fileno=stream.detach())
        raw.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER,
                       struct.pack("ii", 1, 0))
        raw.close()
    except OSError as exc:
        note(f"ABORT fail:{type(exc).__name__}")
        return
    note("ABORTED")


def recv_peek_waited(conn, count):
    """Wait for `count` bytes without consuming them from the socket.

    `MSG_PEEK` leaves the prefix in the receive queue, so a short peek must
    never be extended by appending a later peek: that repeats the same leading
    bytes and can reach `count` without the full record having arrived. Only a
    single peek that already returns `count` bytes satisfies the wait.
    """
    while True:
        chunk = conn.recv(count, socket.MSG_PEEK | socket.MSG_WAITALL)
        if not chunk:
            return None
        if len(chunk) >= count:
            return chunk[:count]


def tls_hello_gate(cert_file, key_file):
    """Report the ClientHello, withhold the server flight, then handshake.

    The caller's TLS stack sends its ClientHello and waits. This peer peeks the
    complete first handshake record without consuming it, reports
    `CLIENT_HELLO`, and sends no server byte until `RELEASE` arrives on
    standard input. It then wraps the same socket for the server side of the
    handshake and reports how the caller's connection terminates.
    """
    srv, port = listen_v4()
    note(f"READY {port}")
    srv.settimeout(ACCEPT_TIMEOUT)
    try:
        conn, _ = srv.accept()
    except socket.timeout:
        note("CONNECTION none")
        srv.close()
        return
    note("CONNECTION accepted")
    conn.settimeout(SOCKET_TIMEOUT)
    try:
        header = recv_peek_waited(conn, 5)
    except OSError as exc:
        note(f"CLIENT_HELLO fail:{type(exc).__name__}")
        conn.close()
        srv.close()
        return
    if header is None or header[0] != 0x16:
        note("CLIENT_HELLO absent")
        conn.close()
        srv.close()
        return
    record_len = int.from_bytes(header[3:5], "big")
    try:
        hello = recv_peek_waited(conn, 5 + record_len)
    except OSError as exc:
        note(f"CLIENT_HELLO fail:{type(exc).__name__}")
        conn.close()
        srv.close()
        return
    if hello is None:
        note("CLIENT_HELLO absent")
        conn.close()
        srv.close()
        return
    note("CLIENT_HELLO")
    line = sys.stdin.readline()
    if line.strip() != "RELEASE":
        note("RELEASE invalid")
        conn.close()
        srv.close()
        return
    try:
        stream = server_context(cert_file, key_file).wrap_socket(
            conn, server_side=True, suppress_ragged_eofs=False)
    except Exception:
        note("HANDSHAKE fail")
        try:
            conn.close()
        except OSError:
            pass
        srv.close()
        return
    note("HANDSHAKE ok")
    srv.close()
    stream.settimeout(SOCKET_TIMEOUT)
    extra = 0
    try:
        while True:
            chunk = stream.recv(4096)
            if chunk == b"":
                note(f"CLOSE clean extra={extra}")
                break
            extra += len(chunk)
    except ssl.SSLEOFError:
        note(f"CLOSE abrupt extra={extra}")
    except OSError as exc:
        note(f"CLOSE error:{type(exc).__name__} extra={extra}")
    finally:
        try:
            stream.close()
        except OSError:
            pass


def tls_handshake(cert_file, key_file, localhost=False):
    if localhost:
        listeners, port, hosts = listen_localhost()
        note(f"READY {port} {','.join(hosts)}")
    else:
        srv, port = listen_v4()
        listeners = [srv]
        note(f"READY {port}")
    conn = accept_any(listeners)
    for srv in listeners:
        srv.close()
    if conn is None:
        note("CONNECTION none")
        return
    note("CONNECTION accepted")
    conn.settimeout(SOCKET_TIMEOUT)
    try:
        stream = server_context(cert_file, key_file).wrap_socket(conn, server_side=True)
        note("HANDSHAKE ok")
        stream.settimeout(SOCKET_TIMEOUT)
        try:
            while True:
                chunk = stream.recv(4096)
                if not chunk:
                    break
            note("EOF")
        except Exception:
            pass
        try:
            stream.close()
        except OSError:
            pass
    except Exception:
        note("HANDSHAKE fail")
        try:
            conn.close()
        except OSError:
            pass


def plain():
    srv, port = listen_v4()
    note(f"READY {port}")
    srv.settimeout(ACCEPT_TIMEOUT)
    try:
        conn, _ = srv.accept()
    except socket.timeout:
        note("CONNECTION none")
        return
    note("CONNECTION accepted")
    conn.settimeout(SOCKET_TIMEOUT)
    try:
        while True:
            chunk = conn.recv(4096)
            if not chunk:
                break
        note("EOF")
    except Exception:
        pass
    finally:
        try:
            conn.close()
        except OSError:
            pass


def main(argv):
    if len(argv) < 2:
        note("PEER error=missing mode")
        return 2
    mode = argv[1]
    if mode == "tls-exchange" and len(argv) == 4:
        tls_exchange(argv[2], argv[3])
    elif mode == "tls-handshake" and len(argv) == 4:
        tls_handshake(argv[2], argv[3])
    elif mode == "tls-truncate" and len(argv) == 4:
        tls_truncate(argv[2], argv[3])
    elif mode == "tls-close" and len(argv) in (4, 5):
        sentinel_size = int(argv[4]) if len(argv) == 5 else 0
        tls_close(argv[2], argv[3], sentinel_size)
    elif mode == "tls-handshake-localhost" and len(argv) == 4:
        tls_handshake(argv[2], argv[3], localhost=True)
    elif mode == "tls-withhold" and len(argv) == 4:
        tls_withhold(argv[2], argv[3])
    elif mode == "tls-backpressure" and len(argv) == 4:
        tls_backpressure(argv[2], argv[3])
    elif mode == "tls-reset" and len(argv) == 4:
        tls_reset(argv[2], argv[3])
    elif mode == "tls-hello-gate" and len(argv) == 4:
        tls_hello_gate(argv[2], argv[3])
    elif mode == "plain" and len(argv) == 2:
        plain()
    else:
        note(f"PEER error=bad arguments for {mode}")
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
