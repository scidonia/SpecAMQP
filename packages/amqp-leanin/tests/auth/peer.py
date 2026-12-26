#!/usr/bin/env python3
"""Independent loopback peer for the authentication contracts.

The compiled Lean caller owns every assertion; this peer only reports what it
observed on the wire, one flushed line per observation. It parses the SASL
header, the mechanisms frame it sends, the caller's SASL frames and AMQP values
with its own codec, and writes real frames. It asserts nothing.

Modes:

  auth-plain (AUTH1, AUTH2): one connection; SASL PLAIN exchange followed by
  the AMQP Open exchange. Reports READY <port>, CONNECTION accepted|none,
  HANDSHAKE ok|fail, SASL_INIT <mechanism> <initial-response-hex>, TRACE
  <events>, TEARDOWN eof|closed|timeout.

  auth-challenge (AUTH3): one connection; after the first sasl-init sends one
  sasl-challenge carrying A2-CHALLENGE and then a successful sasl-outcome, and
  counts every later SASL frame and AMQP byte. Reports READY <port>, CONNECTION
  accepted|none, HANDSHAKE ok|fail, SASL_INIT PLAIN bytes=<n>,
  CHALLENGE_SENT <hex>, SASL_FRAMES init=<n> response=<n> amqp=<yes|no>,
  AMQP_AFTER octets=<n> amqp_header=<0|1> amqp_open=<0|1>,
  TEARDOWN eof|closed|timeout.

  auth-reject-matrix (AUTH4): four sequential connections; connection i
  receives a sasl-outcome carrying sasl-code i (1 auth, 2 sys, 3 sys-perm,
  4 sys-temp), drains to EOF, waits for the barrier line CONNECT_RETURNED <i>
  on standard input, then performs one nonblocking accept. Per row reports
  ACCEPTED <i>, CONNECTION accepted|none, HANDSHAKE ok|fail,
  SASL_INIT PLAIN bytes=<n>, OUTCOME_SENT <name> <code>,
  AMQP_AFTER octets=<n> amqp_header=<0|1> amqp_open=<0|1>,
  TEARDOWN eof|closed|timeout, BARRIER ok|invalid,
  SECOND_ACCEPT none|accepted, and REPORT index=<i> accepted=<n>
  second=<none|accepted> init=<n> response=<n> outcome=<name>. `accepted` is the
  count of accepted connections observed for that row.

  auth-route (AUTH5): a control connection followed by one subject connection.
  The control reads the fixed AMQP header the caller writes with public
  Channel.write; the subject route is selected by its first application bytes.
  Reports READY <port>, CONTROL header=<hex> ok|mismatch,
  CONTROL closed extra=<n>, SUBJECT_CONNECTION accepted|none,
  SUBJECT_HANDSHAKE ok|fail, SASL_INIT <mechanism> <hex> only on the SASL
  route, MATRIX control=<ok|mismatch> route=<amqp|sasl|none> bytes=<n>
  init=<hex|-> amqp_open=<0|1>, TEARDOWN eof|closed|timeout.

  auth-tls-gate (AUTH6): a trusted and an untrusted listener in one process,
  with the same counted stream on both legs. Reports READY <trusted-port>
  <untrusted-port>, TRUSTED_CONNECTION accepted|none,
  TRUSTED_HANDSHAKE ok|fail, SASL_INIT <mechanism> <hex>,
  TRUSTED_APP_BYTES <n>, UNVERIFIED_CONNECTION accepted|none,
  UNVERIFIED_HANDSHAKE ok|fail, UNVERIFIED_APP_BYTES <n>,
  TEARDOWN eof|closed|timeout.

  auth-redact (AUTH7): two sequential connections; connection 1 succeeds and
  completes AMQP Open, connection 2 receives sasl-code 1 (auth). The peer
  never reports initial-response bytes in this mode. Reports READY <port>,
  CONNECTION <1|2> accepted|none, HANDSHAKE <1|2> ok|fail,
  SASL_INIT <1|2> <mechanism> redacted, OUTCOME 1 ok, OUTCOME 2 auth,
  TEARDOWN <1|2> eof|closed|timeout.

  auth-sb-plain (AUTH9): one connection; announces the Service Bus observed
  mechanism list MSSBCBS, PLAIN, ANONYMOUS, EXTERNAL, completes the SASL PLAIN
  exchange followed by the AMQP Open exchange. Reports READY <port>,
  CONNECTION accepted|none, HANDSHAKE ok|fail,
  MECHANISMS MSSBCBS,PLAIN,ANONYMOUS,EXTERNAL, SASL_INIT <mechanism>
  <initial-response-hex>, TRACE <events>, TEARDOWN eof|closed|timeout.

Only loopback addresses are bound. Socket timeouts bound accept, setup, and
teardown liveness; no assertion depends on elapsed time.
"""

import socket
import ssl
import sys

ACCEPT_TIMEOUT = 15.0
SOCKET_TIMEOUT = 10.0

AMQP_HEADER = b"AMQP\x00\x01\x00\x00"
SASL_HEADER = b"AMQP\x03\x01\x00\x00"

SASL_MECHANISMS = 0x40
SASL_INIT = 0x41
SASL_CHALLENGE = 0x42
SASL_RESPONSE = 0x43
SASL_OUTCOME = 0x44

SASL_PERFORMATIVES = {
    SASL_MECHANISMS: "sasl-mechanisms",
    SASL_INIT: "sasl-init",
    SASL_CHALLENGE: "sasl-challenge",
    SASL_RESPONSE: "sasl-response",
    SASL_OUTCOME: "sasl-outcome",
}

AMQP_PERFORMATIVES = {
    0x10: "open",
    0x11: "begin",
    0x12: "attach",
    0x13: "flow",
    0x14: "transfer",
    0x15: "disposition",
    0x16: "detach",
    0x17: "end",
}

PLAIN = "PLAIN"
SB_MECHANISMS = ("MSSBCBS", "PLAIN", "ANONYMOUS", "EXTERNAL")
CHALLENGE_PAYLOAD = b"A2-CHALLENGE"
OUTCOME_NAMES = {1: "auth", 2: "sys", 3: "sys-perm", 4: "sys-temp"}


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


def recv_prefix(sock, count):
    """Up to `count` bytes; fewer at end of stream. The protocol header and a
    frame header are both eight bytes, so the caller tells them apart after the
    read rather than by a peek."""
    data = b""
    while len(data) < count:
        chunk = sock.recv(count - len(data))
        if not chunk:
            break
        data += chunk
    return data


def listen_v4():
    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.bind(("127.0.0.1", 0))
    srv.listen(8)
    return srv, srv.getsockname()[1]


def server_context(cert_file, key_file):
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    ctx.load_cert_chain(cert_file, key_file)
    ctx.minimum_version = ssl.TLSVersion.TLSv1_2
    return ctx


def accept_raw(srv):
    srv.settimeout(ACCEPT_TIMEOUT)
    try:
        conn, _ = srv.accept()
        return conn
    except socket.timeout:
        return None


def wrap_server(conn, context):
    conn.settimeout(SOCKET_TIMEOUT)
    try:
        stream = context.wrap_socket(conn, server_side=True)
        stream.settimeout(SOCKET_TIMEOUT)
        return stream, True
    except Exception:
        try:
            conn.close()
        except OSError:
            pass
        return None, False


# --- AMQP 1.0 value codec -------------------------------------------------
#
# A decoded value is a tuple: ("null",), ("bool", b), ("int", n), ("str", s),
# ("sym", s), ("bin", b), or ("list", [v...]).


def enc_null():
    return b"\x40"


def enc_bool(bit):
    return b"\x41" if bit else b"\x42"


def enc_ubyte(n):
    return b"\x50" + bytes([n])


def enc_uint(n):
    if n < 256:
        return b"\x52" + bytes([n])
    return b"\x70" + n.to_bytes(4, "big")


def enc_str(text):
    body = text.encode("utf-8")
    if len(body) < 256:
        return b"\xa1" + bytes([len(body)]) + body
    return b"\xb1" + len(body).to_bytes(4, "big") + body


def enc_sym(text):
    body = text.encode("utf-8")
    if len(body) < 256:
        return b"\xa3" + bytes([len(body)]) + body
    return b"\xb3" + len(body).to_bytes(4, "big") + body


def enc_bin(payload):
    if len(payload) < 256:
        return b"\xa0" + bytes([len(payload)]) + payload
    return b"\xb0" + len(payload).to_bytes(4, "big") + payload


def enc_list(items):
    if not items:
        return b"\x45"
    body = b"".join(items)
    if len(body) + 1 < 256 and len(items) < 256:
        return b"\xc0" + bytes([len(body) + 1, len(items)]) + body
    return (b"\xd0" + (len(body) + 4).to_bytes(4, "big")
            + len(items).to_bytes(4, "big") + body)


def enc_described(code, value):
    return b"\x00" + b"\x53" + bytes([code]) + value


def _need(data, off, count):
    if off + count > len(data):
        raise ValueError("value extends past the buffer")
    return int.from_bytes(data[off:off + count], "big", signed=False)


def read_with_constructor(code, data, off):
    if code == 0x40:
        return ("null",), off
    if code == 0x41:
        return ("bool", True), off
    if code == 0x42:
        return ("bool", False), off
    if code == 0x56:
        return ("bool", _need(data, off, 1) != 0), off + 1
    if code == 0x50:
        return ("int", _need(data, off, 1)), off + 1
    if code == 0x60:
        return ("int", _need(data, off, 2)), off + 2
    if code == 0x70:
        return ("int", _need(data, off, 4)), off + 4
    if code == 0x52:
        return ("int", _need(data, off, 1)), off + 1
    if code == 0x43:
        return ("int", 0), off
    if code == 0x80:
        return ("int", _need(data, off, 8)), off + 8
    if code == 0x53:
        return ("int", _need(data, off, 1)), off + 1
    if code == 0x44:
        return ("int", 0), off
    if code == 0x51:
        return ("int", int.from_bytes(data[off:off + 1], "big", signed=True)), off + 1
    if code == 0x61:
        return ("int", int.from_bytes(data[off:off + 2], "big", signed=True)), off + 2
    if code == 0x71:
        return ("int", int.from_bytes(data[off:off + 4], "big", signed=True)), off + 4
    if code == 0x54:
        return ("int", int.from_bytes(data[off:off + 1], "big", signed=True)), off + 1
    if code == 0x81:
        return ("int", int.from_bytes(data[off:off + 8], "big", signed=True)), off + 8
    if code == 0x55:
        return ("int", int.from_bytes(data[off:off + 1], "big", signed=True)), off + 1
    if code == 0xa0:
        size = _need(data, off, 1)
        return ("bin", bytes(data[off + 1:off + 1 + size])), off + 1 + size
    if code == 0xb0:
        size = _need(data, off, 4)
        return ("bin", bytes(data[off + 4:off + 4 + size])), off + 4 + size
    if code == 0xa1:
        size = _need(data, off, 1)
        return ("str", bytes(data[off + 1:off + 1 + size]).decode("utf-8")), off + 1 + size
    if code == 0xb1:
        size = _need(data, off, 4)
        return ("str", bytes(data[off + 4:off + 4 + size]).decode("utf-8")), off + 4 + size
    if code == 0xa3:
        size = _need(data, off, 1)
        return ("sym", bytes(data[off + 1:off + 1 + size]).decode("utf-8")), off + 1 + size
    if code == 0xb3:
        size = _need(data, off, 4)
        return ("sym", bytes(data[off + 4:off + 4 + size]).decode("utf-8")), off + 4 + size
    if code == 0x45:
        return ("list", []), off
    if code == 0xc0:
        size = _need(data, off, 1)
        count = _need(data, off + 1, 1)
        end = off + 1 + size
        pos = off + 2
        items = []
        for _ in range(count):
            item, pos = read_value(data, pos)
            items.append(item)
        if pos != end:
            raise ValueError("list8 size disagrees with its elements")
        return ("list", items), end
    if code == 0xd0:
        size = _need(data, off, 4)
        count = _need(data, off + 4, 4)
        end = off + 4 + size
        pos = off + 8
        items = []
        for _ in range(count):
            item, pos = read_value(data, pos)
            items.append(item)
        if pos != end:
            raise ValueError("list32 size disagrees with its elements")
        return ("list", items), end
    if code == 0x00:
        descriptor, pos = read_value(data, off)
        value, pos = read_value(data, pos)
        return ("described", descriptor, value), pos
    raise ValueError(f"unsupported AMQP type code 0x{code:02x}")


def read_value(data, off):
    if off >= len(data):
        raise ValueError("value past the end of the buffer")
    return read_with_constructor(data[off], data, off + 1)


def int_of(value):
    return value[1] if value and value[0] == "int" else None


def bool_of(value):
    return value[1] if value and value[0] == "bool" else None


def text_of(value):
    if value and value[0] in ("str", "sym"):
        return value[1]
    return str(value)


def field(items, index):
    if 0 < index <= len(items):
        return items[index - 1]
    return ("null",)


# --- Frames ---------------------------------------------------------------


def frame(channel, body, payload=b""):
    content = body + payload
    return ((8 + len(content)).to_bytes(4, "big")
            + bytes([2, 0]) + channel.to_bytes(2, "big") + content)


def sasl_frame(body):
    content = body
    return ((8 + len(content)).to_bytes(4, "big")
            + bytes([2, 1]) + (0).to_bytes(2, "big") + content)


def open_body(container):
    return enc_described(0x10, enc_list([enc_str(container)]))


def begin_body(next_outgoing, incoming, outgoing):
    return enc_described(0x11, enc_list([
        enc_null(), enc_uint(next_outgoing), enc_uint(incoming),
        enc_uint(outgoing)]))


def attach_body(name, handle, receiver_role, initial_delivery_count=None):
    items = [enc_str(name), enc_uint(handle), enc_bool(receiver_role)]
    if initial_delivery_count is not None:
        items += [enc_null()] * 6 + [enc_uint(initial_delivery_count)]
    return enc_described(0x12, enc_list(items))


def flow_body(next_incoming, incoming, next_outgoing, outgoing, handle,
              delivery_count, link_credit):
    return enc_described(0x13, enc_list([
        enc_uint(next_incoming), enc_uint(incoming), enc_uint(next_outgoing),
        enc_uint(outgoing), enc_uint(handle), enc_uint(delivery_count),
        enc_uint(link_credit)]))


def sasl_mechanisms_body():
    return enc_described(SASL_MECHANISMS, enc_list([enc_sym(PLAIN)]))


def enc_sym_array(symbols):
    """Encode a `multiple symbol` field value: array8 of symbol8 elements."""
    encoded = [name.encode("utf-8") for name in symbols]
    body = b"\xa3" + b"".join(
        bytes([len(item)]) + item for item in encoded)
    return b"\xe0" + bytes([len(body) + 1, len(symbols)]) + body


def sasl_mechanisms_body_sb():
    return enc_described(SASL_MECHANISMS,
                         enc_list([enc_sym_array(SB_MECHANISMS)]))


def sasl_challenge_body(payload):
    return enc_described(SASL_CHALLENGE, enc_list([enc_bin(payload)]))


def sasl_outcome_body(code):
    return enc_described(SASL_OUTCOME, enc_list([enc_ubyte(code)]))


def parse_body(content, performatives):
    value, _ = read_value(content, 0)
    if value[0] != "described":
        return None, []
    code = int_of(value[1])
    body = value[2]
    items = body[1] if body[0] == "list" else []
    return performatives.get(code), items


def read_frame(stream, head=None):
    """One frame, or None at end of stream."""
    head = recv_exact(stream, 8) if head is None else head
    if head is None:
        return None
    size = int.from_bytes(head[0:4], "big")
    doff = head[4]
    frame_type = head[5]
    if size < 8:
        raise ValueError(f"frame header declares {size} octets")
    rest = recv_exact(stream, size - 8)
    if rest is None:
        raise ValueError("frame body truncated")
    body_start = doff * 4 - 8
    if body_start < 0 or body_start > len(rest):
        raise ValueError("DOFF puts the body outside the frame")
    return frame_type, rest[body_start:]


def read_sasl_frame(stream, head=None):
    received = read_frame(stream, head)
    if received is None:
        return None
    frame_type, content = received
    if frame_type != 1:
        raise ValueError(f"expected a SASL frame, got type {frame_type}")
    name, items = parse_body(content, SASL_PERFORMATIVES)
    return name, items


def init_fields(items):
    mechanism = text_of(field(items, 1))
    response = field(items, 2)
    response_hex = response[1].hex() if response[0] == "bin" else "-"
    response_len = len(response[1]) if response[0] == "bin" else 0
    return mechanism, response_hex, response_len


def report_init(items):
    mechanism, response_hex, _ = init_fields(items)
    note(f"SASL_INIT {mechanism} {response_hex}")


def try_send(stream, data):
    try:
        stream.sendall(data)
        return True
    except (ssl.SSLEOFError, OSError):
        return False


# --- TLS handshake and AMQP setup ----------------------------------------

class CountedStream:
    """A TLS stream that counts the application bytes the caller sent."""

    def __init__(self, stream):
        self.stream = stream
        self.application_bytes = 0

    def recv(self, count):
        chunk = self.stream.recv(count)
        self.application_bytes += len(chunk)
        return chunk

    def sendall(self, data):
        return self.stream.sendall(data)


def send_flow(stream, incoming=64, credit=8, handle=20):
    stream.sendall(frame(0, flow_body(0, incoming, 0, 64, handle, 0, credit)))


def amqp_setup_after_header(stream):
    """Exchange Open, Begin, and both attaches after the caller's protocol
    header has been read. Returns whether the setup completed."""
    stream.sendall(AMQP_HEADER)
    opened = read_frame(stream)
    if opened is None:
        return False
    name, _ = parse_body(opened[1], AMQP_PERFORMATIVES)
    if name != "open":
        return False
    stream.sendall(frame(0, open_body("amqp-leanin-peer")))
    begun = read_frame(stream)
    if begun is None:
        return False
    name, _ = parse_body(begun[1], AMQP_PERFORMATIVES)
    if name != "begin":
        return False
    stream.sendall(frame(0, begin_body(0, 64, 64)))
    for _ in range(2):
        attached = read_frame(stream)
        if attached is None:
            return False
        name, _ = parse_body(attached[1], AMQP_PERFORMATIVES)
        if name != "attach":
            return False
    stream.sendall(frame(0, attach_body("receive", 30, False, 0)))
    stream.sendall(frame(0, attach_body("send", 20, True)))
    return True


def drain_to_eof(stream):
    """Drain frames to end of stream, reporting the teardown kind."""
    try:
        while True:
            received = read_frame(stream)
            if received is None:
                return "eof"
    except socket.timeout:
        return "timeout"
    except (ssl.SSLEOFError, OSError, ValueError):
        return "closed"


def read_after_decision(stream):
    """Count SASL frames and AMQP bytes arriving after a decision frame.

    Returns (extra_init, response, amqp_header, amqp_open, teardown, octets).
    """
    counted = CountedStream(stream)
    init_count = 0
    response_count = 0
    amqp_header = 0
    amqp_open = 0
    teardown = "eof"
    try:
        while True:
            head = recv_prefix(counted, 8)
            if len(head) == 0:
                teardown = "eof"
                break
            if len(head) < 8:
                teardown = "closed"
                break
            if head == AMQP_HEADER:
                amqp_header = 1
                received = read_frame(counted)
                if received is not None:
                    name, _ = parse_body(received[1], AMQP_PERFORMATIVES)
                    if name == "open":
                        amqp_open = 1
                while True:
                    received = read_frame(counted)
                    if received is None:
                        teardown = "eof"
                        break
                break
            received = read_sasl_frame(counted, head)
            if received is None:
                teardown = "eof"
                break
            name, _ = received
            if name == "sasl-init":
                init_count += 1
            elif name == "sasl-response":
                response_count += 1
    except socket.timeout:
        teardown = "timeout"
    except (ssl.SSLEOFError, OSError, ValueError):
        teardown = "closed"
    return (init_count, response_count, amqp_header, amqp_open,
            teardown, counted.application_bytes)


def sasl_header_exchange(stream):
    """Read the caller's SASL header, send the peer header and mechanisms,
    then read the caller's sasl-init. Returns the sasl-init items or None."""
    head = recv_exact(stream, 8)
    if head != SASL_HEADER:
        return None
    stream.sendall(SASL_HEADER)
    stream.sendall(sasl_frame(sasl_mechanisms_body()))
    received = read_sasl_frame(stream)
    if received is None or received[0] != "sasl-init":
        return None
    return received[1]


# --- Modes ----------------------------------------------------------------


def run_auth_plain(srv, context):
    conn = accept_raw(srv)
    if conn is None:
        note("CONNECTION none")
        return
    note("CONNECTION accepted")
    stream, ok = wrap_server(conn, context)
    if not ok:
        note("HANDSHAKE fail")
        return
    note("HANDSHAKE ok")
    trace = []
    try:
        head = recv_exact(stream, 8)
        if head != SASL_HEADER:
            note("ERROR protocol")
            return
        trace.append("sasl-header")
        stream.sendall(SASL_HEADER)
        stream.sendall(sasl_frame(sasl_mechanisms_body()))
        trace.append("sasl-mechanisms")
        received = read_sasl_frame(stream)
        if received is None or received[0] != "sasl-init":
            note("ERROR protocol")
            return
        trace.append("sasl-init")
        report_init(received[1])
        stream.sendall(sasl_frame(sasl_outcome_body(0)))
        trace.append("sasl-outcome")
        head = recv_exact(stream, 8)
        if head != AMQP_HEADER:
            note("ERROR protocol")
            return
        trace.append("amqp-header")
        if not amqp_setup_after_header(stream):
            note("ERROR amqp")
            return
        trace.append("amqp-open")
        send_flow(stream)
        note("TRACE " + ",".join(trace))
        note("TEARDOWN " + drain_to_eof(stream))
    except Exception:
        note("ERROR peer")
    finally:
        try:
            stream.close()
        except OSError:
            pass


def run_auth_sb_plain(srv, context):
    conn = accept_raw(srv)
    if conn is None:
        note("CONNECTION none")
        return
    note("CONNECTION accepted")
    stream, ok = wrap_server(conn, context)
    if not ok:
        note("HANDSHAKE fail")
        return
    note("HANDSHAKE ok")
    trace = []
    try:
        head = recv_exact(stream, 8)
        if head != SASL_HEADER:
            note("ERROR protocol")
            return
        trace.append("sasl-header")
        stream.sendall(SASL_HEADER)
        stream.sendall(sasl_frame(sasl_mechanisms_body_sb()))
        note("MECHANISMS " + ",".join(SB_MECHANISMS))
        trace.append("sasl-mechanisms")
        received = read_sasl_frame(stream)
        if received is None or received[0] != "sasl-init":
            note("ERROR protocol")
            return
        trace.append("sasl-init")
        report_init(received[1])
        stream.sendall(sasl_frame(sasl_outcome_body(0)))
        trace.append("sasl-outcome")
        head = recv_exact(stream, 8)
        if head != AMQP_HEADER:
            note("ERROR protocol")
            return
        trace.append("amqp-header")
        if not amqp_setup_after_header(stream):
            note("ERROR amqp")
            return
        trace.append("amqp-open")
        send_flow(stream)
        note("TRACE " + ",".join(trace))
        note("TEARDOWN " + drain_to_eof(stream))
    except Exception:
        note("ERROR peer")
    finally:
        try:
            stream.close()
        except OSError:
            pass


def run_auth_challenge(srv, context):
    conn = accept_raw(srv)
    if conn is None:
        note("CONNECTION none")
        return
    note("CONNECTION accepted")
    stream, ok = wrap_server(conn, context)
    if not ok:
        note("HANDSHAKE fail")
        return
    note("HANDSHAKE ok")
    try:
        head = recv_exact(stream, 8)
        if head != SASL_HEADER:
            note("ERROR protocol")
            return
        stream.sendall(SASL_HEADER)
        stream.sendall(sasl_frame(sasl_mechanisms_body()))
        received = read_sasl_frame(stream)
        if received is None or received[0] != "sasl-init":
            note("ERROR protocol")
            return
        mechanism, _, response_len = init_fields(received[1])
        note(f"SASL_INIT {mechanism} bytes={response_len}")
        try_send(stream, sasl_frame(sasl_challenge_body(CHALLENGE_PAYLOAD)))
        note(f"CHALLENGE_SENT {CHALLENGE_PAYLOAD.hex()}")
        try_send(stream, sasl_frame(sasl_outcome_body(0)))
        extra_init, response_count, amqp_header, amqp_open, teardown, octets = \
            read_after_decision(stream)
        total_init = 1 + extra_init
        amqp = "yes" if (amqp_header or amqp_open) else "no"
        note(f"SASL_FRAMES init={total_init} response={response_count} amqp={amqp}")
        note(f"AMQP_AFTER octets={octets} amqp_header={amqp_header} "
             f"amqp_open={amqp_open}")
        note("TEARDOWN " + teardown)
    except Exception:
        note("ERROR peer")
    finally:
        try:
            stream.close()
        except OSError:
            pass


def run_auth_reject_matrix(srv, context):
    try:
        for row in range(1, 5):
            name = OUTCOME_NAMES[row]
            conn = accept_raw(srv)
            if conn is None:
                note("CONNECTION none")
                return
            note(f"ACCEPTED {row}")
            note("CONNECTION accepted")
            stream, ok = wrap_server(conn, context)
            if not ok:
                note("HANDSHAKE fail")
                return
            note("HANDSHAKE ok")
            try:
                head = recv_exact(stream, 8)
                if head != SASL_HEADER:
                    note("ERROR protocol")
                    return
                stream.sendall(SASL_HEADER)
                stream.sendall(sasl_frame(sasl_mechanisms_body()))
                received = read_sasl_frame(stream)
                if received is None or received[0] != "sasl-init":
                    note("ERROR protocol")
                    return
                mechanism, _, response_len = init_fields(received[1])
                note(f"SASL_INIT {mechanism} bytes={response_len}")
                try_send(stream, sasl_frame(sasl_outcome_body(row)))
                note(f"OUTCOME_SENT {name} {row}")
                extra_init, response_count, amqp_header, amqp_open, teardown, octets = \
                    read_after_decision(stream)
                total_init = 1 + extra_init
                note(f"AMQP_AFTER octets={octets} amqp_header={amqp_header} "
                     f"amqp_open={amqp_open}")
                note("TEARDOWN " + teardown)
                try:
                    stream.close()
                except OSError:
                    pass
                line = sys.stdin.readline().strip()
                barrier_ok = line == f"CONNECT_RETURNED {row}"
                note("BARRIER " + ("ok" if barrier_ok else "invalid"))
                second = "none"
                row_accepted = 1
                srv.settimeout(0.0)
                try:
                    extra_conn, _ = srv.accept()
                    second = "accepted"
                    row_accepted += 1
                    try:
                        extra_conn.close()
                    except OSError:
                        pass
                except (BlockingIOError, socket.timeout, OSError):
                    pass
                note(f"SECOND_ACCEPT {second}")
                note(f"REPORT index={row} accepted={row_accepted} "
                     f"second={second} init={total_init} "
                     f"response={response_count} outcome={name}")
            except Exception:
                note("ERROR peer")
                return
            finally:
                try:
                    stream.close()
                except OSError:
                    pass
    finally:
        pass


def run_auth_route(srv, context):
    control_state = "mismatch"
    try:
        conn = accept_raw(srv)
        if conn is None:
            note("CONTROL header=- mismatch")
            note("CONTROL closed extra=0")
        else:
            stream, ok = wrap_server(conn, context)
            if not ok:
                note("ERROR control_handshake")
                return
            try:
                head = recv_prefix(stream, 8)
                if len(head) == 8 and head == AMQP_HEADER:
                    control_state = "ok"
                else:
                    control_state = "mismatch"
                shown = head.hex() if head else "-"
                note(f"CONTROL header={shown} {control_state}")
                extra = 0
                try:
                    while True:
                        chunk = stream.recv(4096)
                        if not chunk:
                            break
                        extra += len(chunk)
                except (ssl.SSLEOFError, OSError, socket.timeout):
                    pass
                note(f"CONTROL closed extra={extra}")
            finally:
                try:
                    stream.close()
                except OSError:
                    pass

        conn = accept_raw(srv)
        if conn is None:
            note("SUBJECT_CONNECTION none")
            note(f"MATRIX control={control_state} route=none bytes=0 init=- amqp_open=0")
            note("TEARDOWN timeout")
            return
        note("SUBJECT_CONNECTION accepted")
        stream, ok = wrap_server(conn, context)
        if not ok:
            note("SUBJECT_HANDSHAKE fail")
            note(f"MATRIX control={control_state} route=none bytes=0 init=- amqp_open=0")
            note("TEARDOWN closed")
            return
        note("SUBJECT_HANDSHAKE ok")
        counted = CountedStream(stream)
        try:
            try:
                head = recv_prefix(counted, 8)
            except (ssl.SSLEOFError, OSError):
                head = b""
            bytes_n = len(head)
            route = "none"
            init_text = "-"
            amqp_open = 0
            if bytes_n == 8 and head == AMQP_HEADER:
                route = "amqp"
                if amqp_setup_after_header(counted):
                    amqp_open = 1
                    send_flow(counted)
            elif bytes_n == 8 and head == SASL_HEADER:
                route = "sasl"
                counted.sendall(SASL_HEADER)
                counted.sendall(sasl_frame(sasl_mechanisms_body()))
                received = read_sasl_frame(counted)
                if received is not None and received[0] == "sasl-init":
                    mechanism, init_text, _ = init_fields(received[1])
                    note(f"SASL_INIT {mechanism} {init_text}")
                    counted.sendall(sasl_frame(sasl_outcome_body(0)))
                    head2 = recv_exact(counted, 8)
                    if head2 == AMQP_HEADER:
                        if amqp_setup_after_header(counted):
                            amqp_open = 1
                            send_flow(counted)
            teardown = drain_to_eof(counted)
            note(f"MATRIX control={control_state} route={route} bytes={bytes_n} "
                 f"init={init_text} amqp_open={amqp_open}")
            note("TEARDOWN " + teardown)
        finally:
            try:
                stream.close()
            except OSError:
                pass
    except Exception:
        note("ERROR peer")


def run_auth_tls_gate(trusted_srv, trusted_context, untrusted_srv,
                      untrusted_context):
    try:
        conn = accept_raw(trusted_srv)
        if conn is None:
            note("TRUSTED_CONNECTION none")
            note("TRUSTED_APP_BYTES 0")
        else:
            note("TRUSTED_CONNECTION accepted")
            stream, ok = wrap_server(conn, trusted_context)
            if not ok:
                note("TRUSTED_HANDSHAKE fail")
                note("TRUSTED_APP_BYTES 0")
            else:
                note("TRUSTED_HANDSHAKE ok")
                counted = CountedStream(stream)
                try:
                    items = sasl_header_exchange(counted)
                    if items is None:
                        note("ERROR trusted_protocol")
                    else:
                        report_init(items)
                        counted.sendall(sasl_frame(sasl_outcome_body(0)))
                        head = recv_exact(counted, 8)
                        if head != AMQP_HEADER:
                            note("ERROR trusted_protocol")
                        elif not amqp_setup_after_header(counted):
                            note("ERROR trusted_amqp")
                        else:
                            send_flow(counted)
                            note(f"TRUSTED_APP_BYTES {counted.application_bytes}")
                            drain_to_eof(counted)
                except Exception:
                    note("ERROR peer")
                finally:
                    try:
                        stream.close()
                    except OSError:
                        pass

        conn = accept_raw(untrusted_srv)
        if conn is None:
            note("UNVERIFIED_CONNECTION none")
            note("UNVERIFIED_APP_BYTES 0")
            note("TEARDOWN timeout")
            return
        note("UNVERIFIED_CONNECTION accepted")
        stream, ok = wrap_server(conn, untrusted_context)
        if not ok:
            note("UNVERIFIED_HANDSHAKE fail")
            note("UNVERIFIED_APP_BYTES 0")
            note("TEARDOWN closed")
            return
        note("UNVERIFIED_HANDSHAKE ok")
        counted = CountedStream(stream)
        try:
            teardown = drain_to_eof(counted)
            note(f"UNVERIFIED_APP_BYTES {counted.application_bytes}")
            note("TEARDOWN " + teardown)
        finally:
            try:
                stream.close()
            except OSError:
                pass
    except Exception:
        note("ERROR peer")


def run_auth_redact(srv, context):
    for index in (1, 2):
        try:
            conn = accept_raw(srv)
            if conn is None:
                note(f"CONNECTION {index} none")
                return
            note(f"CONNECTION {index} accepted")
            stream, ok = wrap_server(conn, context)
            if not ok:
                note(f"HANDSHAKE {index} fail")
                return
            note(f"HANDSHAKE {index} ok")
            try:
                head = recv_exact(stream, 8)
                if head != SASL_HEADER:
                    note("ERROR protocol")
                    return
                stream.sendall(SASL_HEADER)
                stream.sendall(sasl_frame(sasl_mechanisms_body()))
                received = read_sasl_frame(stream)
                if received is None or received[0] != "sasl-init":
                    note("ERROR protocol")
                    return
                mechanism, _, _ = init_fields(received[1])
                note(f"SASL_INIT {index} {mechanism} redacted")
                if index == 1:
                    try_send(stream, sasl_frame(sasl_outcome_body(0)))
                    note("OUTCOME 1 ok")
                    head2 = recv_exact(stream, 8)
                    if head2 != AMQP_HEADER or not amqp_setup_after_header(stream):
                        note("ERROR amqp")
                        return
                    send_flow(stream)
                    teardown = drain_to_eof(stream)
                    note(f"TEARDOWN {index} {teardown}")
                else:
                    try_send(stream, sasl_frame(sasl_outcome_body(1)))
                    note("OUTCOME 2 auth")
                    teardown = drain_to_eof(stream)
                    note(f"TEARDOWN {index} {teardown}")
            finally:
                try:
                    stream.close()
                except OSError:
                    pass
        except Exception:
            note("ERROR peer")
            return


MODES = {
    "auth-plain": run_auth_plain,
    "auth-sb-plain": run_auth_sb_plain,
    "auth-challenge": run_auth_challenge,
    "auth-reject-matrix": run_auth_reject_matrix,
    "auth-route": run_auth_route,
    "auth-redact": run_auth_redact,
}


def main(argv):
    if len(argv) == 6 and argv[1] == "auth-tls-gate":
        trusted_cert, trusted_key = argv[2], argv[3]
        untrusted_cert, untrusted_key = argv[4], argv[5]
        trusted_srv, trusted_port = listen_v4()
        untrusted_srv, untrusted_port = listen_v4()
        trusted_context = server_context(trusted_cert, trusted_key)
        untrusted_context = server_context(untrusted_cert, untrusted_key)
        note(f"READY {trusted_port} {untrusted_port}")
        try:
            run_auth_tls_gate(trusted_srv, trusted_context, untrusted_srv,
                              untrusted_context)
        except Exception:
            note("ERROR peer")
        finally:
            try:
                trusted_srv.close()
            except OSError:
                pass
            try:
                untrusted_srv.close()
            except OSError:
                pass
        return 0
    if len(argv) == 4 and argv[1] in MODES:
        cert_file, key_file = argv[2], argv[3]
        srv, port = listen_v4()
        context = server_context(cert_file, key_file)
        note(f"READY {port}")
        try:
            MODES[argv[1]](srv, context)
        except Exception:
            note("ERROR peer")
        finally:
            try:
                srv.close()
            except OSError:
                pass
        return 0
    sys.stderr.write("usage: peer.py MODE CERT KEY\n")
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
