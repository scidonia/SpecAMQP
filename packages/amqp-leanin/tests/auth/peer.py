#!/usr/bin/env python3
"""Independent loopback peer for the A2 authentication contracts.

The interpreted Lean caller owns every assertion; this peer only reports what it
observed on the wire, one flushed line per observation. It parses the SASL
header, the mechanisms frame it sends, the caller's `sasl-init` and any later
`sasl-response`, and then either continues into the AMQP handshake or records
that the caller closed without an application byte.

Common lines:

  READY <port>
  CONNECTION accepted | CONNECTION none
  HANDSHAKE ok | HANDSHAKE fail
  TEARDOWN eof | TEARDOWN closed

`auth-plain` (AUTH1, AUTH7): one connection. The caller may begin with the AMQP
protocol header (the base behaviour) or with the SASL header; the peer reports
the ordered events it parsed and, after the caller's `sasl-init`, answers with a
successful `sasl-outcome` before the AMQP handshake. It reports

  SASL_INIT <mechanism> <initial-response-hex or ->
  TRACE <comma-separated event list>

where the events are `sasl-header`, `sasl-mechanisms`, `sasl-init`,
`sasl-outcome`, `amqp-header`, and `amqp-open`, in the order observed.

`auth-challenge` (AUTH2): one connection. After the caller's `sasl-init` it sends
a valid `sasl-challenge` and then a successful `sasl-outcome`, counts every
later SASL frame, and completes the AMQP handshake if the caller proceeds. It
reports

  CHALLENGE_SENT
  OUTCOME_SENT ok
  AMQP_AFTER_CHALLENGE           (only when the caller proceeded)
  SASL_FRAMES init=<n> response=<n> amqp=<yes|no>

`auth-reject` (AUTH4): one connection. After the caller's `sasl-init` it sends a
`sasl-outcome` carrying the declared `auth` code, drains to EOF, waits for the
`CONNECT_RETURNED` barrier on standard input, then performs one nonblocking
accept to show whether a second connection arrived. It reports

  ACCEPTED 1
  SASL_INIT <mechanism> <initial-response-hex or ->
  OUTCOME_SENT auth
  BARRIER ok | BARRIER invalid
  SECOND_ACCEPT none | SECOND_ACCEPT accepted
  REPORT accepted=<n> second=<none|accepted> init=<n> response=<n> outcome=auth

`auth-matrix` (AUTH12): one control connection followed by one subject
connection. The control reads the fixed AMQP header the caller writes with
public `Channel.write`, affirmatively exercising the same application-byte
reader the subject uses; the subject's first bytes select the route. It reports

  CONTROL header=<hex> ok | CONTROL header=<hex> mismatch
  CONTROL closed extra=<n>
  SUBJECT route=amqp | SUBJECT route=sasl | SUBJECT partial <hex>
  SASL_INIT <mechanism> <initial-response-hex or ->
  SUBJECT closed
  MATRIX control=<ok|mismatch> route=<amqp|sasl|none> bytes=<n> init=<hex or ->

`bytes` counts the application bytes the subject sent before the route was
decided: eight for a protocol header, zero when the caller closed before writing
anything, and the partial length otherwise.

`auth-tls-gate` (AUTH3): two listeners in one process. The trusted listener
accepts one connection and runs the `auth-plain` exchange on a counted stream,
reporting the parsed SASL fields and the application bytes it read; the
unverified listener then accepts one connection presenting the untrusted chain
and reports how many TLS application bytes it received before the stream ended
or the handshake failed. It reports

  READY <trusted-port> <unverified-port>
  TRUSTED_APP_BYTES <n or ->
  UNVERIFIED_APP_BYTES <n>

Only loopback addresses are bound. Socket timeouts bound accept, read, and
teardown liveness; no certificate is generated and no assertion depends on
elapsed time.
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
# The one challenge and the one response payload this peer uses. They are fixed
# and distinct from the caller's credential tuple, so a report of either names
# the peer's own bytes rather than the caller's.
CHALLENGE_PAYLOAD = b"A2-CHALLENGE"
# The `sasl-code` choice names code 1 `auth`.
AUTH_CODE = 1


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
    """Up to `count` bytes; fewer at end of stream. A protocol header and a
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


def accept_one(srv, context):
    srv.settimeout(ACCEPT_TIMEOUT)
    try:
        conn, _ = srv.accept()
    except socket.timeout:
        note("CONNECTION none")
        return None
    note("CONNECTION accepted")
    conn.settimeout(SOCKET_TIMEOUT)
    try:
        stream = context.wrap_socket(conn, server_side=True)
    except Exception:
        note("HANDSHAKE fail")
        try:
            conn.close()
        except OSError:
            pass
        return None
    note("HANDSHAKE ok")
    stream.settimeout(SOCKET_TIMEOUT)
    return stream


# --- AMQP 1.0 value codec -------------------------------------------------
#
# The peer parses the caller's actual frames rather than byte patterns. A
# decoded value is a tuple: ("null",), ("bool", b), ("int", n), ("str", s),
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
        raise ValueError("value runs past the buffer")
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
    """One frame with the given type, or None at end of stream."""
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


def report_init(items):
    mechanism = text_of(field(items, 1))
    response = field(items, 2)
    response_hex = response[1].hex() if response[0] == "bin" else "-"
    note(f"SASL_INIT {mechanism} {response_hex}")


def try_send(stream, data):
    """Send, tolerating a caller that has already ended. A refused challenge or
    a rejected credential ends the caller's exchange before it reads the frames
    that follow, and that must not stop the peer reporting what it observed."""
    try:
        stream.sendall(data)
        return True
    except (ssl.SSLEOFError, OSError):
        return False


# --- TLS handshake and AMQP setup ----------------------------------------

class CountedStream:
    """A TLS stream that counts the application bytes the caller sent.

    Both gate legs are measured the same way: every decrypted byte the peer
    reads is application data, so a zero count means no SASL header, no AMQP
    header, and no frame ever arrived on that connection.
    """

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
        note("OPEN fail")
        return False
    name, _ = parse_body(opened[1], AMQP_PERFORMATIVES)
    if name != "open":
        note("OPEN fail")
        return False
    note("OPEN ok")
    stream.sendall(frame(0, open_body("amqp-leanin-peer")))
    begun = read_frame(stream)
    if begun is None:
        note("BEGIN fail")
        return False
    name, _ = parse_body(begun[1], AMQP_PERFORMATIVES)
    if name != "begin":
        note("BEGIN fail")
        return False
    note("BEGIN ok")
    stream.sendall(frame(0, begin_body(0, 64, 64)))
    for _ in range(2):
        attached = read_frame(stream)
        if attached is None:
            note("ATTACH fail")
            return False
        name, items = parse_body(attached[1], AMQP_PERFORMATIVES)
        if name != "attach":
            note("ATTACH fail")
            return False
        note(f"ATTACH {text_of(field(items, 1))} {int_of(field(items, 2))} "
             f"{bool_of(field(items, 3))}")
    stream.sendall(frame(0, attach_body("receive", 30, False, 0)))
    stream.sendall(frame(0, attach_body("send", 20, True)))
    return True


def drain_to_eof(stream):
    try:
        while True:
            received = read_frame(stream)
            if received is None:
                note("TEARDOWN eof")
                return
            name, items = parse_body(received[1], AMQP_PERFORMATIVES)
            if name == "flow":
                note("FLOW")
            elif name == "disposition":
                note("DISPOSITION")
            elif name is not None:
                note(f"FRAME {name}")
    except (ssl.SSLEOFError, OSError, ValueError):
        note("TEARDOWN closed")


def drain_control(stream):
    extra = 0
    try:
        while True:
            chunk = stream.recv(4096)
            if not chunk:
                break
            extra += len(chunk)
    except (ssl.SSLEOFError, OSError, ValueError):
        pass
    note(f"CONTROL closed extra={extra}")


def drain_counted(stream):
    """Read to the end of a stream, letting CountedStream account for the bytes."""
    try:
        while True:
            chunk = stream.recv(4096)
            if not chunk:
                break
    except (ssl.SSLEOFError, OSError, ValueError):
        pass


# --- Modes ----------------------------------------------------------------


def auth_plain(stream):
    trace = []
    head = recv_exact(stream, 8)
    if head is None:
        note("PROTOCOL fail")
        return
    if head == AMQP_HEADER:
        trace.append("amqp-header")
        if not amqp_setup_after_header(stream):
            return
        trace.append("amqp-open")
        send_flow(stream)
        note("TRACE " + ",".join(trace))
        drain_to_eof(stream)
        return
    if head != SASL_HEADER:
        note("PROTOCOL fail")
        return
    trace.append("sasl-header")
    stream.sendall(SASL_HEADER)
    stream.sendall(sasl_frame(sasl_mechanisms_body()))
    trace.append("sasl-mechanisms")
    received = read_sasl_frame(stream)
    if received is None:
        note("PROTOCOL fail")
        return
    name, items = received
    if name != "sasl-init":
        note(f"PROTOCOL unexpected {name}")
        return
    trace.append("sasl-init")
    report_init(items)
    stream.sendall(sasl_frame(sasl_outcome_body(0)))
    trace.append("sasl-outcome")
    head = recv_exact(stream, 8)
    if head != AMQP_HEADER:
        note("PROTOCOL fail")
        return
    trace.append("amqp-header")
    if not amqp_setup_after_header(stream):
        return
    trace.append("amqp-open")
    send_flow(stream)
    note("TRACE " + ",".join(trace))
    drain_to_eof(stream)


def auth_challenge(stream):
    trace = []
    head = recv_exact(stream, 8)
    if head != SASL_HEADER:
        note("PROTOCOL fail")
        return
    trace.append("sasl-header")
    stream.sendall(SASL_HEADER)
    stream.sendall(sasl_frame(sasl_mechanisms_body()))
    trace.append("sasl-mechanisms")
    received = read_sasl_frame(stream)
    if received is None or received[0] != "sasl-init":
        note("PROTOCOL fail")
        return
    trace.append("sasl-init")
    report_init(received[1])
    try_send(stream, sasl_frame(sasl_challenge_body(CHALLENGE_PAYLOAD)))
    trace.append("sasl-challenge")
    note("CHALLENGE_SENT")
    try_send(stream, sasl_frame(sasl_outcome_body(0)))
    trace.append("sasl-outcome")
    note("OUTCOME_SENT ok")
    init_count = 1
    response_count = 0
    amqp = False
    while True:
        head = recv_prefix(stream, 8)
        if len(head) == 0:
            note("TEARDOWN eof")
            break
        if len(head) < 8:
            note("TEARDOWN closed")
            break
        if head == AMQP_HEADER:
            note("AMQP_AFTER_CHALLENGE")
            amqp = True
            if amqp_setup_after_header(stream):
                send_flow(stream)
            drain_to_eof(stream)
            break
        try:
            received = read_sasl_frame(stream, head)
        except ValueError:
            note("TEARDOWN closed")
            break
        if received is None:
            note("TEARDOWN eof")
            break
        name, items = received
        if name == "sasl-init":
            init_count += 1
            report_init(items)
        elif name == "sasl-response":
            response_count += 1
            response = field(items, 1)
            payload = response[1].hex() if response[0] == "bin" else "-"
            note(f"SASL_RESPONSE {payload}")
            stream.sendall(sasl_frame(sasl_outcome_body(0)))
            note("OUTCOME_SENT ok")
    note(f"SASL_FRAMES init={init_count} response={response_count} "
         f"amqp={'yes' if amqp else 'no'}")
    note("TRACE " + ",".join(trace))


def auth_reject(stream, srv):
    note("ACCEPTED 1")
    head = recv_exact(stream, 8)
    if head != SASL_HEADER:
        note("PROTOCOL fail")
        return
    stream.sendall(SASL_HEADER)
    stream.sendall(sasl_frame(sasl_mechanisms_body()))
    received = read_sasl_frame(stream)
    if received is None or received[0] != "sasl-init":
        note("PROTOCOL fail")
        return
    report_init(received[1])
    try_send(stream, sasl_frame(sasl_outcome_body(AUTH_CODE)))
    note("OUTCOME_SENT auth")
    init_count = 1
    response_count = 0
    while True:
        head = recv_prefix(stream, 8)
        if len(head) == 0:
            note("TEARDOWN eof")
            break
        if len(head) < 8:
            note("TEARDOWN closed")
            break
        if head == AMQP_HEADER:
            note("AMQP_AFTER_REJECT")
            drain_to_eof(stream)
            break
        try:
            received = read_sasl_frame(stream, head)
        except ValueError:
            note("TEARDOWN closed")
            break
        if received is None:
            note("TEARDOWN eof")
            break
        name, items = received
        if name == "sasl-init":
            init_count += 1
            report_init(items)
        elif name == "sasl-response":
            response_count += 1
            response = field(items, 1)
            payload = response[1].hex() if response[0] == "bin" else "-"
            note(f"SASL_RESPONSE {payload}")
    line = sys.stdin.readline().strip()
    note("BARRIER " + ("ok" if line == "CONNECT_RETURNED" else "invalid"))
    second = "none"
    srv.settimeout(0.0)
    try:
        conn, _ = srv.accept()
        second = "accepted"
        conn.close()
    except (BlockingIOError, socket.timeout, OSError):
        pass
    note(f"SECOND_ACCEPT {second}")
    note(f"REPORT accepted=1 second={second} init={init_count} "
         f"response={response_count} outcome=auth")


def auth_matrix(srv, context):
    control = accept_one(srv, context)
    if control is None:
        note("MATRIX control=none route=none bytes=0 init=-")
        return
    head = recv_prefix(control, 8)
    control_bytes = len(head)
    if control_bytes == 8 and head == AMQP_HEADER:
        control_state = "ok"
        note(f"CONTROL header={head.hex()} ok")
    else:
        control_state = "mismatch"
        shown = head.hex() if control_bytes else "-"
        note(f"CONTROL header={shown} mismatch")
    drain_control(control)
    try:
        control.close()
    except OSError:
        pass

    subject = accept_one(srv, context)
    if subject is None:
        note("MATRIX control=" + control_state + " route=none bytes=0 init=-")
        return
    head = recv_prefix(subject, 8)
    bytes_n = len(head)
    route = "none"
    init_text = "-"
    if bytes_n == 8 and head == AMQP_HEADER:
        route = "amqp"
        if amqp_setup_after_header(subject):
            send_flow(subject)
        drain_to_eof(subject)
    elif bytes_n == 8 and head == SASL_HEADER:
        route = "sasl"
        subject.sendall(SASL_HEADER)
        subject.sendall(sasl_frame(sasl_mechanisms_body()))
        received = read_sasl_frame(subject)
        if received is not None and received[0] == "sasl-init":
            response = field(received[1], 2)
            init_text = response[1].hex() if response[0] == "bin" else "-"
            report_init(received[1])
            subject.sendall(sasl_frame(sasl_outcome_body(0)))
            head = recv_exact(subject, 8)
            if head == AMQP_HEADER and amqp_setup_after_header(subject):
                send_flow(subject)
        drain_to_eof(subject)
        note("SUBJECT route=sasl")
    else:
        if bytes_n:
            note(f"SUBJECT partial {head.hex()}")
        drain_to_eof(subject)
    note("SUBJECT closed")
    note(f"MATRIX control={control_state} route={route} bytes={bytes_n} "
         f"init={init_text}")


def auth_tls_gate(trusted_srv, trusted_context, unverified_srv,
                  unverified_context):
    """One trusted TLS peer, then one unverified TLS peer.

    The trusted leg is the affirmative control: the same counted reader that
    accounts for the unverified leg's bytes must observe the caller's real SASL
    and AMQP octets. The unverified leg presents a chain the caller does not
    trust, so the caller is expected to refuse during the handshake and leave
    the application byte count at zero.
    """
    trusted = accept_one(trusted_srv, trusted_context)
    if trusted is None:
        note("TRUSTED_APP_BYTES -")
    else:
        counted = CountedStream(trusted)
        auth_plain(counted)
        note(f"TRUSTED_APP_BYTES {counted.application_bytes}")
        try:
            trusted.close()
        except OSError:
            pass
    unverified = accept_one(unverified_srv, unverified_context)
    if unverified is None:
        note("UNVERIFIED_APP_BYTES 0")
        return
    counted = CountedStream(unverified)
    drain_counted(counted)
    note(f"UNVERIFIED_APP_BYTES {counted.application_bytes}")
    try:
        unverified.close()
    except OSError:
        pass


MODES = {
    "auth-plain": auth_plain,
    "auth-challenge": auth_challenge,
    "auth-reject": auth_reject,
    "auth-matrix": auth_matrix,
}


def main(argv):
    if len(argv) == 6 and argv[1] == "auth-tls-gate":
        trusted_cert, trusted_key = argv[2], argv[3]
        unverified_cert, unverified_key = argv[4], argv[5]
        trusted_srv, trusted_port = listen_v4()
        unverified_srv, unverified_port = listen_v4()
        trusted_context = server_context(trusted_cert, trusted_key)
        unverified_context = server_context(unverified_cert, unverified_key)
        note(f"READY {trusted_port} {unverified_port}")
        try:
            auth_tls_gate(trusted_srv, trusted_context, unverified_srv,
                          unverified_context)
        except (ssl.SSLEOFError, ConnectionError, BrokenPipeError):
            note("PEER error:connection")
        finally:
            trusted_srv.close()
            unverified_srv.close()
        return 0
    if len(argv) == 4 and argv[1] in MODES:
        cert_file, key_file = argv[2], argv[3]
        mode = MODES[argv[1]]
        srv, port = listen_v4()
        context = server_context(cert_file, key_file)
        note(f"READY {port}")
        try:
            if argv[1] == "auth-matrix":
                mode(srv, context)
            else:
                stream = accept_one(srv, context)
                if stream is None:
                    return 1
                if argv[1] == "auth-reject":
                    mode(stream, srv)
                else:
                    mode(stream)
                try:
                    stream.close()
                except OSError:
                    pass
        except (ssl.SSLEOFError, ConnectionError, BrokenPipeError):
            note("PEER error:connection")
        finally:
            srv.close()
        return 0
    sys.stderr.write("usage: peer.py MODE CERT KEY\n")
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
