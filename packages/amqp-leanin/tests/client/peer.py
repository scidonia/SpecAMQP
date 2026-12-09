#!/usr/bin/env python3
"""Independent loopback peer for the client contracts.

The interpreted Lean caller owns every assertion; this peer only reports what it
observed on the wire, one flushed line per observation:

  READY <port>
  CONNECTION accepted | CONNECTION none
  HANDSHAKE ok | HANDSHAKE fail
  PROTOCOL ok | PROTOCOL fail
  OPEN ok | OPEN fail
  BEGIN ok | BEGIN fail
  ATTACH <name> <handle> <role>
  BEGIN_SENT <next-outgoing-id> <incoming-window> <outgoing-window>
  FLOW <next-incoming-id> <incoming-window> <next-outgoing-id> \
       <outgoing-window> <handle> <delivery-count> <link-credit>
  FLOW_SENT <handle> <next-incoming-id> <incoming-window> <next-outgoing-id> \
       <outgoing-window> <delivery-count> <link-credit>
  RECEIVER_FLOW <next-incoming-id> <incoming-window> <next-outgoing-id> \
       <outgoing-window> <handle> <delivery-count> <link-credit>
  OUTBOUND <delivery-id> <delivery-tag-hex> <message-format> <data-hex> <other-sections>
  OUTBOUND parse-fail <detail>
  INBOUND <data-hex>
  READY_ZERO
  DISPOSITION <role> <first> <last> <settled>
  ZERO_FLOW_PROCESSED
  FOREIGN_SENT <data-hex>
  TEARDOWN eof
  PEER error:<Type>

A flow field that the frame left unset is reported as `-`. `FLOW` and
`RECEIVER_FLOW` read each field with `int_of`, which yields nothing both for an
unset field and for a field that is not an integer, so `flow_report` shows both
as `-` and the caller compares parsed numeric fields rather than token
presence. `FLOW_SENT` reports the fields the peer itself left unset as `-`.

`OPEN`, `BEGIN`, and `ATTACH` report the caller's own frames as parsed; the peer
sends its Open, Begin, sender attach on handle 30, and receiver attach on handle
20 in answer. `OUTBOUND` reports the message the caller's Transfer carried: the
delivery-number and tag it named, its message-format, the octets of every Data
section it parsed, and how many sections were not Data. A message the peer cannot
parse is reported as `OUTBOUND parse-fail` rather than guessed at.

Modes:
  amqp-exchange CERT KEY                  one AMQP exchange: parse the caller's
                                          Transfer and its Data message, then send
                                          a distinct Data message back on the
                                          peer's sender handle 30
  amqp-zero-credit CERT KEY               complete Open/Begin/Attach, wait for the
                                          caller's receiver flow, then on the
                                          caller's FLOW line send a zero-credit
                                          flow on handle 20 and one inbound
                                          delivery on handle 30; the caller's
                                          settled disposition for that delivery
                                          proves the preceding flow was processed
  amqp-zero-credit-stop CERT KEY          the zero-credit setup, then a positive
                                          flow once the caller releases it after
                                          resolving its stop
  amqp-foreign-channel CERT KEY           positive-credit setup, then one Transfer
                                          on channel 1 for the peer's sender
                                          handle 30
  amqp-begin-seven CERT KEY               begin with next-outgoing-id 7, report the
                                          caller's receiver flow, then grant
                                          positive sender credit
  amqp-concurrent CERT KEY                positive-credit setup, then parse two
                                          complete caller Transfers
  amqp-window CERT KEY                    flow on handle 20 with incoming-window 0,
                                          then on the caller's REOPEN line a flow
                                          with incoming-window 1 and one inbound
                                          barrier delivery, then parse one Transfer
  amqp-flow-missing-next-incoming CERT KEY  a handle-20 flow that leaves
                                          next-incoming-id unset
  amqp-flow-missing-delivery-count CERT KEY a handle-20 flow that leaves
                                          delivery-count unset
  amqp-flow-string-credit CERT KEY        a handle-20 flow whose link-credit is a
                                          string
  amqp-session-field-matrix CERT KEY      seven sequential exchanges on one
                                          listener, each carrying one wrong
                                          mandatory session field and reporting
                                          that exchange separately
  amqp-flow-handle-routing CERT KEY       three routing exchanges on one
                                          listener, whose first Flow names an
                                          unknown numeric handle, a string
                                          handle, or no handle with link fields
                                          set, followed by a valid handle-20
                                          credit flow; then the session-only
                                          window control that refuses a send and
                                          reopens the window
  amqp-outcome-settlement CERT KEY        two caller Transfers, then an unsettled
                                          accepted disposition and a settled one
                                          over delivery 0, each barrier-ordered
  amqp-reverse-range CERT KEY             two caller Transfers, then a disposition
                                          whose first exceeds its last
  amqp-fatal-handle CERT KEY              positive-credit setup, then a Transfer
                                          naming an unknown peer handle

Only loopback addresses are bound. Socket timeouts bound accept, read, and
teardown liveness; no certificate is generated here and no assertion depends on
elapsed time.
"""

import socket
import ssl
import sys

ACCEPT_TIMEOUT = 15.0
SOCKET_TIMEOUT = 10.0

PROTOCOL_HEADER = b"AMQP\x00\x01\x00\x00"

DATA_DESCRIPTOR = 0x75
PERFORMATIVES = {
    0x10: "open",
    0x11: "begin",
    0x12: "attach",
    0x13: "flow",
    0x14: "transfer",
    0x15: "disposition",
    0x16: "detach",
    0x17: "end",
    0x18: "close",
}

# The peer's own link endpoints: it attaches a sender endpoint on handle 30 for
# the caller's receiver link, and a receiver endpoint on handle 20 for the
# caller's sender link. Both are contract inputs, fixed here and in driver.lean.
PEER_SENDER_HANDLE = 30
PEER_RECEIVER_HANDLE = 20
SENDER_INITIAL_DELIVERY_COUNT = 0
PEER_SESSION_NEXT_OUTGOING_ID = 0
PEER_SESSION_INCOMING_WINDOW = 64
PEER_SESSION_OUTGOING_WINDOW = 64

# C1's two messages and the inbound probes. Fixed here and in driver.lean; the
# exchange payloads differ so an echo cannot satisfy the response relation.
EXCHANGE_REQUEST = b"A1:C1:request"
EXCHANGE_RESPONSE = b"A1:C1:response"
ZERO_CREDIT_DELIVERY = b"A1:C1a:probe"
FOREIGN_DELIVERY = b"A1:C1b:foreign-item"
WINDOW_BARRIER = b"A1:C2a:barrier"
DELIVERY_TAG = b"\x00\x00\x00\x00"

# The sender-link credit grant the peer's receiver flow carries. C1a and C1d
# start with zero.
EXCHANGE_SENDER_CREDIT = 8
ZERO_SENDER_CREDIT = 0

# C2e's seven exchanges, in the order the caller drives them: the performative,
# the one mandatory session field it carries wrong, and the wrong value —
# `None` for an unset field, a string for the AMQP string `"64"`.
SESSION_FIELD_CASES = (
    (1, "flow-next-outgoing-null", "flow", "next-outgoing-id", None),
    (2, "flow-next-outgoing-string", "flow", "next-outgoing-id", "64"),
    (3, "flow-incoming-window-null", "flow", "incoming-window", None),
    (4, "flow-incoming-window-string", "flow", "incoming-window", "64"),
    (5, "flow-outgoing-window-null", "flow", "outgoing-window", None),
    (6, "flow-outgoing-window-string", "flow", "outgoing-window", "64"),
    (7, "begin-next-outgoing-null", "begin", "next-outgoing-id", None),
)
SESSION_FIELD_MATRIX_MODE = "amqp-session-field-matrix"

# C3, C3a, and C4's fixed barrier payloads. Each differs from the messages the
# caller sends, so an echoed or misrouted message cannot satisfy a barrier.
C3_FIRST_BARRIER = b"A1:C3:barrier-1"
C3_SECOND_BARRIER = b"A1:C3:barrier-2"
C3A_BARRIER = b"A1:C3a:barrier"
C4_FATAL_DELIVERY = b"A1:C4:fatal"
C4_UNKNOWN_HANDLE = 99
SECOND_BARRIER_TAG = b"\x00\x00\x00\x01"

# C2f's three handle-routing exchanges, in the order the caller drives them. The
# first Flow's only difference from a valid handle-20 receiver flow is its
# handle: an unknown numeric handle 99, the AMQP string "20", or no handle at
# all while delivery-count and link-credit are set. `handle_report` is what
# `flow_sent_text` prints for the handle; the unset case uses its `-` marker.
C2F_HANDLE_CASES = (
    (1, "unknown-numeric-handle", "uint", 99, C4_UNKNOWN_HANDLE),
    (2, "string-handle", "string", "20", "str(20)"),
    (3, "handle-less-with-link-fields", "absent", None, "-"),
)
C2F_CONTROL = b"A1:C2f:control"
C2F_BLOCKED = b"A1:C2f:blocked"
C2F_AFTER_REOPEN = b"A1:C2f:after-reopen"
C2F_FIRST_BARRIER = b"A1:C2f:barrier-1"
C2F_SECOND_BARRIER = b"A1:C2f:barrier-2"

# The declared `accepted` outcome: descriptor 36 with an empty list. The caller
# derives the same code from the generated table and compares the state value it
# decoded from the wire with this report of the value the peer encoded.
ACCEPTED_OUTCOME_CODE = 36
ACCEPTED_STATE_REPORT = f"described:{ACCEPTED_OUTCOME_CODE}:[]"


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


def server_context(cert_file, key_file):
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    ctx.load_cert_chain(cert_file, key_file)
    ctx.minimum_version = ssl.TLSVersion.TLSv1_2
    return ctx


# --- AMQP 1.0 value codec -------------------------------------------------
#
# The peer parses the caller's actual frames rather than byte patterns, so it
# carries the small part of the AMQP type system these scenarios exchange. A
# decoded value is a tuple: ("null",), ("bool", b), ("int", n), ("str", s),
# ("sym", s), ("bin", b), ("list", [v...]), ("map", [(k, v)...]),
# ("array", constructor, [v...]), or ("described", descriptor, value).


def enc_null():
    return b"\x40"


def enc_bool(bit):
    return b"\x41" if bit else b"\x42"


def enc_uint(n):
    if n < 256:
        return b"\x52" + bytes([n])
    return b"\x70" + n.to_bytes(4, "big")


def enc_str(text):
    body = text.encode("utf-8")
    if len(body) < 256:
        return b"\xa1" + bytes([len(body)]) + body
    return b"\xb1" + len(body).to_bytes(4, "big") + body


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
        value = _need(data, off, 1) != 0
        return ("bool", value), off + 1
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
    if code == 0xc1:
        size = _need(data, off, 1)
        count = _need(data, off + 1, 1)
        end = off + 1 + size
        pos = off + 2
        pairs = []
        for _ in range(count):
            key, pos = read_value(data, pos)
            value, pos = read_value(data, pos)
            pairs.append((key, value))
        if pos != end:
            raise ValueError("map8 size disagrees with its pairs")
        return ("map", pairs), end
    if code == 0xd1:
        size = _need(data, off, 4)
        count = _need(data, off + 4, 4)
        end = off + 4 + size
        pos = off + 8
        pairs = []
        for _ in range(count):
            key, pos = read_value(data, pos)
            value, pos = read_value(data, pos)
            pairs.append((key, value))
        if pos != end:
            raise ValueError("map32 size disagrees with its pairs")
        return ("map", pairs), end
    if code == 0xe0:
        size = _need(data, off, 1)
        count = _need(data, off + 1, 1)
        end = off + 1 + size
        pos = off + 2
        constructor = _need(data, pos, 1)
        pos += 1
        items = []
        for _ in range(count):
            item, pos = read_with_constructor(constructor, data, pos)
            items.append(item)
        if pos != end:
            raise ValueError("array8 size disagrees with its elements")
        return ("array", constructor, items), end
    if code == 0xf0:
        size = _need(data, off, 4)
        count = _need(data, off + 4, 4)
        end = off + 4 + size
        pos = off + 8
        constructor = _need(data, pos, 1)
        pos += 1
        items = []
        for _ in range(count):
            item, pos = read_with_constructor(constructor, data, pos)
            items.append(item)
        if pos != end:
            raise ValueError("array32 size disagrees with its elements")
        return ("array", constructor, items), end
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


def open_body(container):
    return enc_described(0x10, enc_list([enc_str(container)]))


def begin_body(next_outgoing, incoming, outgoing):
    return enc_described(0x11, enc_list([
        enc_null(), enc_uint(next_outgoing), enc_uint(incoming),
        enc_uint(outgoing)]))


def begin_body_items(items):
    return enc_described(0x11, enc_list(items))


def attach_body(name, handle, receiver_role, initial_delivery_count=None):
    items = [enc_str(name), enc_uint(handle), enc_bool(receiver_role)]
    if initial_delivery_count is not None:
        # snd-settle-mode, rcv-settle-mode, source, target, unsettled,
        # incomplete-unsettled are left to their declared defaults.
        items += [enc_null()] * 6 + [enc_uint(initial_delivery_count)]
    return enc_described(0x12, enc_list(items))


def flow_body_items(items):
    return enc_described(0x13, enc_list(items))


def flow_body(next_incoming, incoming, next_outgoing, outgoing, handle,
              delivery_count, link_credit):
    return flow_body_items([
        enc_uint(next_incoming), enc_uint(incoming), enc_uint(next_outgoing),
        enc_uint(outgoing), enc_uint(handle), enc_uint(delivery_count),
        enc_uint(link_credit)])


def transfer_body(handle, delivery_id, tag, settled):
    return enc_described(0x14, enc_list([
        enc_uint(handle), enc_uint(delivery_id), enc_bin(tag), enc_uint(0),
        enc_bool(settled)]))


def data_message(payload):
    return enc_described(DATA_DESCRIPTOR, enc_bin(payload))


def flow_sent_text(handle, next_incoming, incoming, next_outgoing, outgoing,
                   delivery_count, link_credit):
    """One FLOW_SENT line. The fields the caller supplies may be `None`, which
    the wire carries as an unset value and the line reports as `-`."""
    def shown(value):
        return "-" if value is None else str(value)
    return (f"FLOW_SENT {handle} {shown(next_incoming)} {incoming} "
            f"{next_outgoing} {outgoing} {shown(delivery_count)} {shown(link_credit)}")


def flow_report(fields):
    """One report of a flow frame's seven leading fields, unset ones as `-`,
    so the caller compares parsed numbers rather than tokens."""
    def shown(index):
        value = int_of(field(fields, index))
        return "-" if value is None else str(value)
    return " ".join(shown(index) for index in range(1, 8))


def read_frame(stream):
    """One frame, or None at end of stream. The header's declared size decides
    how many further octets belong to it, so a frame is never joined to its
    neighbour."""
    head = recv_exact(stream, 8)
    if head is None:
        return None
    if head[:4] == b"AMQP":
        raise ValueError("a second protocol header arrived where a frame was due")
    size = int.from_bytes(head[0:4], "big")
    doff = head[4]
    frame_type = head[5]
    channel = int.from_bytes(head[6:8], "big")
    if size < 8:
        raise ValueError(f"frame header declares {size} octets")
    rest = recv_exact(stream, size - 8)
    if rest is None:
        raise ValueError("frame body truncated")
    if frame_type != 0:
        raise ValueError(f"unexpected frame type {frame_type}")
    body_start = doff * 4 - 8
    if body_start < 0 or body_start > len(rest):
        raise ValueError("DOFF puts the body outside the frame")
    content = rest[body_start:]
    if not content:
        return ("frame", channel, None, [], b"")
    value, used = read_value(content, 0)
    name, fields = performative_of(value)
    return ("frame", channel, name, fields, content[used:])


def performative_of(value):
    if value[0] != "described":
        return None, []
    code = int_of(value[1])
    body = value[2]
    items = body[1] if body[0] == "list" else []
    return PERFORMATIVES.get(code), items


def parse_message_sections(payload):
    """Every section of a message payload, as the peer parsed it: the Data
    sections' octets and the count of sections that were not Data."""
    data = b""
    others = 0
    off = 0
    while off < len(payload):
        value, off = read_value(payload, off)
        if (value[0] == "described" and int_of(value[1]) == DATA_DESCRIPTOR
                and value[2][0] == "bin"):
            data += value[2][1]
        else:
            others += 1
    return data, others


def disposition_text(fields):
    role = bool_of(field(fields, 1))
    first = int_of(field(fields, 2))
    last = int_of(field(fields, 3))
    settled = bool_of(field(fields, 4))
    return f"{role} {first} {last} {settled}"


def report_transfer(received):
    """Report one Transfer's delivered message. Returns the parsed tuple, or
    None when the message could not be read."""
    fields = received[3]
    delivery_id = int_of(field(fields, 2))
    tag = field(fields, 3)
    tag_hex = tag[1].hex() if tag[0] == "bin" else "?"
    message_format = int_of(field(fields, 4))
    try:
        data, others = parse_message_sections(received[4])
    except ValueError as exc:
        note(f"OUTBOUND parse-fail {exc}")
        return None
    note(f"OUTBOUND {delivery_id} {tag_hex} {message_format} {data.hex()} {others}")
    return (delivery_id, message_format, data, others)


# --- TLS handshake and AMQP setup ----------------------------------------


def accept_tls(cert_file, key_file):
    srv, port = listen_v4()
    note(f"READY {port}")
    srv.settimeout(ACCEPT_TIMEOUT)
    try:
        conn, _ = srv.accept()
    except socket.timeout:
        note("CONNECTION none")
        srv.close()
        return None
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
        return None
    note("HANDSHAKE ok")
    srv.close()
    stream.settimeout(SOCKET_TIMEOUT)
    return stream


def accept_stream(srv, context, prefix):
    """Accept and wrap one connection on an existing listener. A failure the
    exchange cannot recover from is reported with that exchange's prefix, so the
    caller can tell a setup failure from the exchange's own result."""
    srv.settimeout(ACCEPT_TIMEOUT)
    try:
        conn, _ = srv.accept()
    except socket.timeout:
        note(f"{prefix} CONNECTION none")
        return None
    note("CONNECTION accepted")
    conn.settimeout(SOCKET_TIMEOUT)
    try:
        stream = context.wrap_socket(conn, server_side=True)
    except Exception:
        note(f"{prefix} HANDSHAKE fail")
        try:
            conn.close()
        except OSError:
            pass
        return None
    note("HANDSHAKE ok")
    stream.settimeout(SOCKET_TIMEOUT)
    return stream


def amqp_setup(stream, next_outgoing=PEER_SESSION_NEXT_OUTGOING_ID):
    """Exchange protocol headers, Open, Begin, and both attaches; return the
    caller's receiver-link handle, or None when the setup did not complete."""
    head = recv_exact(stream, 8)
    if head is None or head[:4] != b"AMQP":
        note("PROTOCOL fail")
        return None
    note("PROTOCOL ok")
    stream.sendall(PROTOCOL_HEADER)
    opened = read_frame(stream)
    if opened is None or opened[2] != "open":
        note("OPEN fail")
        return None
    note("OPEN ok")
    stream.sendall(frame(0, open_body("amqp-leanin-peer")))
    begun = read_frame(stream)
    if begun is None or begun[2] != "begin":
        note("BEGIN fail")
        return None
    note("BEGIN ok")
    stream.sendall(frame(0, begin_body(
        next_outgoing, PEER_SESSION_INCOMING_WINDOW,
        PEER_SESSION_OUTGOING_WINDOW)))
    note(f"BEGIN_SENT {next_outgoing} {PEER_SESSION_INCOMING_WINDOW} "
         f"{PEER_SESSION_OUTGOING_WINDOW}")
    receiver_handle = None
    for _ in range(2):
        attached = read_frame(stream)
        if attached is None or attached[2] != "attach":
            note("ATTACH fail")
            return None
        fields = attached[3]
        name = text_of(field(fields, 1))
        handle = int_of(field(fields, 2))
        role = bool_of(field(fields, 3))
        note(f"ATTACH {name} {handle} {role}")
        if role is True:
            receiver_handle = handle
    stream.sendall(frame(0, attach_body(
        "receive", PEER_SENDER_HANDLE, False, SENDER_INITIAL_DELIVERY_COUNT)))
    stream.sendall(frame(0, attach_body("send", PEER_RECEIVER_HANDLE, True)))
    return receiver_handle


def read_until(stream, wanted):
    """Read frames until one whose performative is `wanted`; report the frames
    seen on the way. None at end of stream."""
    while True:
        received = read_frame(stream)
        if received is None:
            note("TEARDOWN eof")
            return None
        name = received[2]
        if name == wanted:
            return received
        if name == "flow":
            note(f"FLOW {flow_report(received[3])}")
        elif name == "disposition":
            note(f"DISPOSITION {disposition_text(received[3])}")
        elif name is not None:
            note(f"FRAME {name}")


def read_awaiting_flow(stream, receiver_handle):
    """Read until the caller's receiver-link flow names `receiver_handle`,
    reporting that flow's parsed fields. Returns whether it arrived."""
    while True:
        received = read_frame(stream)
        if received is None:
            note("TEARDOWN eof")
            return False
        name = received[2]
        fields = received[3]
        if name == "flow" and int_of(field(fields, 5)) == receiver_handle:
            note(f"RECEIVER_FLOW {flow_report(fields)}")
            return True
        if name == "flow":
            note(f"FLOW {flow_report(fields)}")
        elif name == "disposition":
            note(f"DISPOSITION {disposition_text(fields)}")
        elif name is not None:
            note(f"FRAME {name}")


def send_flow(stream, incoming, credit, next_incoming=0, next_outgoing=0,
              outgoing=PEER_SESSION_OUTGOING_WINDOW,
              handle=PEER_RECEIVER_HANDLE, delivery_count=0):
    stream.sendall(frame(0, flow_body(
        next_incoming, incoming, next_outgoing, outgoing, handle,
        delivery_count, credit)))
    note(flow_sent_text(handle, next_incoming, incoming, next_outgoing,
                        outgoing, delivery_count, credit))


def send_unset_field_flow(stream, items, handle, next_incoming, incoming,
                          next_outgoing, outgoing, delivery_count, link_credit):
    stream.sendall(frame(0, flow_body_items(items)))
    note(flow_sent_text(handle, next_incoming, incoming, next_outgoing,
                        outgoing, delivery_count, link_credit))


def drain_to_eof(stream):
    try:
        while True:
            received = read_frame(stream)
            if received is None:
                note("TEARDOWN eof")
                return
            if received[2] == "disposition":
                note(f"DISPOSITION {disposition_text(received[3])}")
            elif received[2] == "flow":
                note(f"FLOW {flow_report(received[3])}")
    except (ssl.SSLEOFError, OSError, ValueError):
        note("TEARDOWN closed")


def read_release(stream, expected):
    """Read one piped control line and report whether it named `expected`."""
    line = sys.stdin.readline()
    if line.strip() != expected:
        note(f"RELEASE invalid {line.strip()}")
        return False
    return True


def await_inbound_disposition(stream):
    """Wait for the caller's settled receiver-role disposition of delivery 0.
    Returns whether it arrived."""
    while True:
        received = read_frame(stream)
        if received is None:
            note("TEARDOWN eof")
            return False
        name = received[2]
        fields = received[3]
        if name == "disposition":
            note(f"DISPOSITION {disposition_text(fields)}")
            role = bool_of(field(fields, 1))
            first = int_of(field(fields, 2))
            settled = bool_of(field(fields, 4))
            if role is True and first == 0 and settled is True:
                return True
        elif name is not None:
            note(f"FRAME {name}")


def send_zero_credit_phase(stream):
    """The zero-credit flow and the one inbound delivery whose settled
    disposition is the ordering barrier for that flow."""
    send_flow(stream, PEER_SESSION_INCOMING_WINDOW, ZERO_SENDER_CREDIT)
    stream.sendall(frame(
        0, transfer_body(PEER_SENDER_HANDLE, 0, DELIVERY_TAG, False),
        data_message(ZERO_CREDIT_DELIVERY)))
    note(f"INBOUND {ZERO_CREDIT_DELIVERY.hex()}")
    if not await_inbound_disposition(stream):
        return False
    note("ZERO_FLOW_PROCESSED")
    return True


def accepted_state():
    """The accepted outcome exactly as the declared table names it: descriptor
    36 wrapping an empty list."""
    return enc_described(ACCEPTED_OUTCOME_CODE, enc_list([]))


def disposition_sent_text(role_receiver, first, last, settled, state_report):
    """One DISPOSITION_SENT line: the issuer role word, the inclusive range, the
    settled flag, and a canonical marker for the state (`-` when none)."""
    role_word = "receiver" if role_receiver else "sender"
    settled_word = "True" if settled else "False"
    return (f"DISPOSITION_SENT {role_word} {first} {last} "
            f"{settled_word} {state_report}")


def send_outcome_disposition(stream, first, last, settled, state, state_report):
    """Send one receiver-role disposition over the inclusive range, carrying
    `state` (an encoded delivery-state) or none, and report the fields it sent."""
    items = [enc_bool(True), enc_uint(first), enc_uint(last), enc_bool(settled)]
    if state is not None:
        items.append(state)
    stream.sendall(frame(0, enc_described(0x15, enc_list(items))))
    note(disposition_sent_text(True, first, last, settled, state_report))


def read_two_transfers(stream):
    """Parse and report two complete caller Transfers. Returns False when the
    stream ended or a message could not be parsed."""
    for _ in range(2):
        received = read_until(stream, "transfer")
        if received is None:
            return False
        if report_transfer(received) is None:
            return False
    return True


# --- Modes ----------------------------------------------------------------


def amqp_exchange(stream):
    receiver_handle = amqp_setup(stream)
    if receiver_handle is None:
        return
    send_flow(stream, PEER_SESSION_INCOMING_WINDOW, EXCHANGE_SENDER_CREDIT)
    received = read_until(stream, "transfer")
    if received is None:
        return
    if report_transfer(received) is None:
        return
    stream.sendall(frame(
        0, transfer_body(PEER_SENDER_HANDLE, 0, DELIVERY_TAG, False),
        data_message(EXCHANGE_RESPONSE)))
    note(f"INBOUND {EXCHANGE_RESPONSE.hex()}")
    drain_to_eof(stream)


def amqp_zero_credit(stream):
    receiver_handle = amqp_setup(stream)
    if receiver_handle is None:
        return
    if not read_awaiting_flow(stream, receiver_handle):
        return
    note("READY_ZERO")
    if not read_release(stream, "FLOW"):
        return
    if not send_zero_credit_phase(stream):
        return
    drain_to_eof(stream)


def amqp_zero_credit_stop(stream):
    receiver_handle = amqp_setup(stream)
    if receiver_handle is None:
        return
    if not read_awaiting_flow(stream, receiver_handle):
        return
    note("READY_ZERO")
    if not read_release(stream, "FLOW"):
        return
    if not send_zero_credit_phase(stream):
        return
    # The caller has resolved its stop; the positive flow is what ends its
    # credit wait, and the cancellation must still win.
    if not read_release(stream, "CREDIT"):
        return
    send_flow(stream, PEER_SESSION_INCOMING_WINDOW, EXCHANGE_SENDER_CREDIT)
    drain_to_eof(stream)


def amqp_foreign_channel(stream):
    receiver_handle = amqp_setup(stream)
    if receiver_handle is None:
        return
    send_flow(stream, PEER_SESSION_INCOMING_WINDOW, EXCHANGE_SENDER_CREDIT)
    stream.sendall(frame(
        1, transfer_body(PEER_SENDER_HANDLE, 0, DELIVERY_TAG, False),
        data_message(FOREIGN_DELIVERY)))
    note(f"FOREIGN_SENT {FOREIGN_DELIVERY.hex()}")
    drain_to_eof(stream)


def amqp_begin_seven(stream):
    receiver_handle = amqp_setup(stream, next_outgoing=7)
    if receiver_handle is None:
        return
    if not read_awaiting_flow(stream, receiver_handle):
        return
    send_flow(stream, PEER_SESSION_INCOMING_WINDOW, EXCHANGE_SENDER_CREDIT)
    drain_to_eof(stream)


def amqp_concurrent(stream):
    receiver_handle = amqp_setup(stream)
    if receiver_handle is None:
        return
    send_flow(stream, PEER_SESSION_INCOMING_WINDOW, EXCHANGE_SENDER_CREDIT)
    parsed = 0
    while parsed < 2:
        try:
            received = read_until(stream, "transfer")
        except ValueError as exc:
            # The frame reader met bytes that do not belong to the frame the
            # header declared, which is what a split, interleaved write leaves.
            note(f"OUTBOUND parse-fail interleaved:{exc}")
            return
        if received is None:
            return
        if report_transfer(received) is None:
            return
        parsed += 1
    drain_to_eof(stream)


def amqp_window(stream):
    receiver_handle = amqp_setup(stream)
    if receiver_handle is None:
        return
    # The session window is exhausted while the link credit is positive, so
    # connect completes and a send must be refused by the window alone.
    send_flow(stream, 0, EXCHANGE_SENDER_CREDIT)
    if not read_release(stream, "REOPEN"):
        return
    send_flow(stream, 1, EXCHANGE_SENDER_CREDIT)
    stream.sendall(frame(
        0, transfer_body(PEER_SENDER_HANDLE, 0, DELIVERY_TAG, False),
        data_message(WINDOW_BARRIER)))
    note(f"INBOUND {WINDOW_BARRIER.hex()}")
    received = read_until(stream, "transfer")
    if received is None:
        return
    if report_transfer(received) is None:
        return
    drain_to_eof(stream)


def amqp_flow_missing_next_incoming(stream):
    receiver_handle = amqp_setup(stream)
    if receiver_handle is None:
        return
    send_unset_field_flow(
        stream,
        [enc_null(), enc_uint(PEER_SESSION_INCOMING_WINDOW), enc_uint(0),
         enc_uint(PEER_SESSION_OUTGOING_WINDOW), enc_uint(PEER_RECEIVER_HANDLE),
         enc_uint(0), enc_uint(EXCHANGE_SENDER_CREDIT)],
        PEER_RECEIVER_HANDLE, None, PEER_SESSION_INCOMING_WINDOW, 0,
        PEER_SESSION_OUTGOING_WINDOW, 0, EXCHANGE_SENDER_CREDIT)
    drain_to_eof(stream)


def amqp_flow_missing_delivery_count(stream):
    receiver_handle = amqp_setup(stream)
    if receiver_handle is None:
        return
    send_unset_field_flow(
        stream,
        [enc_uint(0), enc_uint(PEER_SESSION_INCOMING_WINDOW), enc_uint(0),
         enc_uint(PEER_SESSION_OUTGOING_WINDOW), enc_uint(PEER_RECEIVER_HANDLE),
         enc_null(), enc_uint(EXCHANGE_SENDER_CREDIT)],
        PEER_RECEIVER_HANDLE, 0, PEER_SESSION_INCOMING_WINDOW, 0,
        PEER_SESSION_OUTGOING_WINDOW, None, EXCHANGE_SENDER_CREDIT)
    drain_to_eof(stream)


def amqp_flow_string_credit(stream):
    receiver_handle = amqp_setup(stream)
    if receiver_handle is None:
        return
    send_unset_field_flow(
        stream,
        [enc_uint(0), enc_uint(PEER_SESSION_INCOMING_WINDOW), enc_uint(0),
         enc_uint(PEER_SESSION_OUTGOING_WINDOW), enc_uint(PEER_RECEIVER_HANDLE),
         enc_uint(0), enc_str(str(EXCHANGE_SENDER_CREDIT))],
        PEER_RECEIVER_HANDLE, 0, PEER_SESSION_INCOMING_WINDOW, 0,
        PEER_SESSION_OUTGOING_WINDOW, 0, "str(8)")
    drain_to_eof(stream)


def amqp_outcome_settlement(stream):
    """Two accepted sends, then an unsettled accepted disposition and a settled
    disposition over delivery 0, each ordered by a distinct inbound barrier."""
    receiver_handle = amqp_setup(stream)
    if receiver_handle is None:
        return
    send_flow(stream, PEER_SESSION_INCOMING_WINDOW, EXCHANGE_SENDER_CREDIT)
    if not read_two_transfers(stream):
        return
    if not read_release(stream, "STATE"):
        return
    send_outcome_disposition(stream, 0, 0, False, accepted_state(),
                             ACCEPTED_STATE_REPORT)
    stream.sendall(frame(
        0, transfer_body(PEER_SENDER_HANDLE, 0, DELIVERY_TAG, False),
        data_message(C3_FIRST_BARRIER)))
    note(f"INBOUND {C3_FIRST_BARRIER.hex()}")
    if not read_release(stream, "SETTLE"):
        return
    send_outcome_disposition(stream, 0, 0, True, None, "-")
    stream.sendall(frame(
        0, transfer_body(PEER_SENDER_HANDLE, 1, SECOND_BARRIER_TAG, False),
        data_message(C3_SECOND_BARRIER)))
    note(f"INBOUND {C3_SECOND_BARRIER.hex()}")
    drain_to_eof(stream)


def amqp_reverse_range(stream):
    """Two accepted sends, then a receiver-role disposition whose range runs
    first=1, last=0, followed by one inbound barrier delivery."""
    receiver_handle = amqp_setup(stream)
    if receiver_handle is None:
        return
    send_flow(stream, PEER_SESSION_INCOMING_WINDOW, EXCHANGE_SENDER_CREDIT)
    if not read_two_transfers(stream):
        return
    if not read_release(stream, "SENDS"):
        return
    send_outcome_disposition(stream, 1, 0, True, None, "-")
    stream.sendall(frame(
        0, transfer_body(PEER_SENDER_HANDLE, 0, DELIVERY_TAG, False),
        data_message(C3A_BARRIER)))
    note(f"INBOUND {C3A_BARRIER.hex()}")
    drain_to_eof(stream)


def amqp_fatal_handle(stream):
    """Positive-credit setup, then a channel-0 Transfer naming a peer handle no
    attached sender endpoint holds, and a bounded read for the caller's EOF."""
    receiver_handle = amqp_setup(stream)
    if receiver_handle is None:
        return
    send_flow(stream, PEER_SESSION_INCOMING_WINDOW, EXCHANGE_SENDER_CREDIT)
    if not read_release(stream, "FATAL"):
        return
    stream.sendall(frame(
        0, transfer_body(C4_UNKNOWN_HANDLE, 0, DELIVERY_TAG, False),
        data_message(C4_FATAL_DELIVERY)))
    note(f"FATAL_SENT handle={C4_UNKNOWN_HANDLE}")
    drain_to_eof(stream)


def c2f_handle_item(kind, value):
    """The first Flow's handle field: a numeric handle, the AMQP string `"20"`,
    or an unset handle that still lets delivery-count and link-credit follow."""
    if kind == "uint":
        return enc_uint(value)
    if kind == "string":
        return enc_str(value)
    return enc_null()


def c2f_flow_text(tag, *fields):
    """One prefixed flow report carrying `flow_sent_text`'s field list."""
    return tag + " " + flow_sent_text(*fields).removeprefix("FLOW_SENT ")


def c2f_window_control(stream):
    """Positive sender credit, the caller's control Transfer, then a handle-less
    Flow that sets only the session windows: `next-incoming-id=1`,
    `incoming-window=0`, `next-outgoing-id=0`, `outgoing-window=64`, with every
    link field unset. A distinct inbound barrier orders it; the caller's next
    send must be refused by the exhausted window. On its `REOPEN` line the
    window is reopened by a valid handle-20 Flow and a second barrier orders
    that, and the peer parses exactly the next Transfer the caller sends."""
    prefix = "C2F POSITIVE"
    stream.sendall(frame(0, flow_body(
        0, PEER_SESSION_INCOMING_WINDOW, 0, PEER_SESSION_OUTGOING_WINDOW,
        PEER_RECEIVER_HANDLE, 0, EXCHANGE_SENDER_CREDIT)))
    note(f"{prefix} " + c2f_flow_text(
        "CREDIT_FLOW_SENT", PEER_RECEIVER_HANDLE, 0,
        PEER_SESSION_INCOMING_WINDOW, 0, PEER_SESSION_OUTGOING_WINDOW, 0,
        EXCHANGE_SENDER_CREDIT))
    control = read_until(stream, "transfer")
    if control is None:
        return
    if report_transfer(control) is None:
        return
    stream.sendall(frame(0, flow_body_items(
        [enc_uint(1), enc_uint(0), enc_uint(0),
         enc_uint(PEER_SESSION_OUTGOING_WINDOW)])))
    note(f"{prefix} " + c2f_flow_text(
        "SESSION_FLOW_SENT", "-", 1, 0, 0, PEER_SESSION_OUTGOING_WINDOW,
        None, None))
    stream.sendall(frame(
        0, transfer_body(PEER_SENDER_HANDLE, 0, DELIVERY_TAG, False),
        data_message(C2F_FIRST_BARRIER)))
    note(f"INBOUND {C2F_FIRST_BARRIER.hex()}")
    if not read_release(stream, "REOPEN"):
        return
    stream.sendall(frame(0, flow_body(
        1, PEER_SESSION_INCOMING_WINDOW, 1, PEER_SESSION_OUTGOING_WINDOW,
        PEER_RECEIVER_HANDLE, 1, EXCHANGE_SENDER_CREDIT)))
    note(f"{prefix} " + c2f_flow_text(
        "REOPEN_FLOW_SENT", PEER_RECEIVER_HANDLE, 1,
        PEER_SESSION_INCOMING_WINDOW, 1, PEER_SESSION_OUTGOING_WINDOW, 1,
        EXCHANGE_SENDER_CREDIT))
    stream.sendall(frame(
        0, transfer_body(PEER_SENDER_HANDLE, 1, SECOND_BARRIER_TAG, False),
        data_message(C2F_SECOND_BARRIER)))
    note(f"INBOUND {C2F_SECOND_BARRIER.hex()}")
    after = read_until(stream, "transfer")
    if after is None:
        return
    report_transfer(after)
    drain_to_eof(stream)


def flow_handle_routing(cert_file, key_file):
    """Three sequential handle-routing exchanges, then the session-window
    control, on one listener."""
    srv, port = listen_v4()
    note(f"READY {port}")
    context = server_context(cert_file, key_file)
    try:
        for index, name, kind, value, shown in C2F_HANDLE_CASES:
            prefix = f"C2F {index} {name}"
            stream = accept_stream(srv, context, prefix)
            if stream is None:
                continue
            try:
                receiver_handle = amqp_setup(stream)
                if receiver_handle is None:
                    note(f"{prefix} SETUP fail")
                    continue
                items = [
                    enc_uint(0), enc_uint(PEER_SESSION_INCOMING_WINDOW),
                    enc_uint(0), enc_uint(PEER_SESSION_OUTGOING_WINDOW),
                    c2f_handle_item(kind, value), enc_uint(0),
                    enc_uint(EXCHANGE_SENDER_CREDIT),
                ]
                stream.sendall(frame(0, flow_body_items(items)))
                note(f"{prefix} " + c2f_flow_text(
                    "FLOW_SENT", shown, 0, PEER_SESSION_INCOMING_WINDOW, 0,
                    PEER_SESSION_OUTGOING_WINDOW, 0, EXCHANGE_SENDER_CREDIT))
                stream.sendall(frame(0, flow_body(
                    0, PEER_SESSION_INCOMING_WINDOW, 0,
                    PEER_SESSION_OUTGOING_WINDOW, PEER_RECEIVER_HANDLE, 0,
                    EXCHANGE_SENDER_CREDIT)))
                note(f"{prefix} " + c2f_flow_text(
                    "CREDIT_FLOW_SENT", PEER_RECEIVER_HANDLE, 0,
                    PEER_SESSION_INCOMING_WINDOW, 0,
                    PEER_SESSION_OUTGOING_WINDOW, 0,
                    EXCHANGE_SENDER_CREDIT))
                drain_to_eof(stream)
            except (ssl.SSLEOFError, OSError, ValueError, IndexError) as exc:
                note(f"{prefix} PEER error:{type(exc).__name__}")
            finally:
                try:
                    stream.close()
                except OSError:
                    pass
        stream = accept_stream(srv, context, "C2F POSITIVE")
        if stream is None:
            return
        try:
            if amqp_setup(stream) is None:
                note("C2F POSITIVE SETUP fail")
                return
            c2f_window_control(stream)
        except (ssl.SSLEOFError, OSError, ValueError, IndexError) as exc:
            note(f"C2F POSITIVE PEER error:{type(exc).__name__}")
        finally:
            try:
                stream.close()
            except OSError:
                pass
    finally:
        srv.close()


def wrong_field_value(wrong):
    """The AMQP encoding of a deliberately wrong mandatory field: unset, or the
    string `"64"`."""
    return enc_null() if wrong is None else enc_str(wrong)


def wrong_field_text(wrong):
    return "null" if wrong is None else f"string:{wrong}"


def flow_session_field_variant(stream, prefix, field_name, wrong):
    """Valid Open/Begin/Attach setup, then one handle-20 receiver flow whose only
    wrong mandatory session field is `field_name`."""
    receiver_handle = amqp_setup(stream)
    if receiver_handle is None:
        note(f"{prefix} SETUP fail")
        return
    positions = {"incoming-window": 1, "next-outgoing-id": 2,
                 "outgoing-window": 3}
    items = [
        enc_uint(0), enc_uint(PEER_SESSION_INCOMING_WINDOW),
        enc_uint(0), enc_uint(PEER_SESSION_OUTGOING_WINDOW),
        enc_uint(PEER_RECEIVER_HANDLE), enc_uint(0),
        enc_uint(EXCHANGE_SENDER_CREDIT),
    ]
    items[positions[field_name]] = wrong_field_value(wrong)
    stream.sendall(frame(0, flow_body_items(items)))
    note(f"{prefix} FLOW_SENT {field_name}={wrong_field_text(wrong)}")
    drain_to_eof(stream)


def begin_session_field_variant(stream, prefix, field_name, wrong):
    """Header, Open, and the caller's Begin, answered by an otherwise valid peer
    Begin whose only wrong mandatory session field is `field_name`."""
    head = recv_exact(stream, 8)
    if head is None or head[:4] != b"AMQP":
        note(f"{prefix} SETUP fail protocol")
        return
    note("PROTOCOL ok")
    stream.sendall(PROTOCOL_HEADER)
    opened = read_frame(stream)
    if opened is None or opened[2] != "open":
        note(f"{prefix} SETUP fail open")
        return
    note("OPEN ok")
    stream.sendall(frame(0, open_body("amqp-leanin-peer")))
    begun = read_frame(stream)
    if begun is None or begun[2] != "begin":
        note(f"{prefix} SETUP fail begin")
        return
    note("BEGIN ok")
    positions = {"next-outgoing-id": 1, "incoming-window": 2,
                 "outgoing-window": 3}
    items = [
        enc_null(), enc_uint(PEER_SESSION_NEXT_OUTGOING_ID),
        enc_uint(PEER_SESSION_INCOMING_WINDOW),
        enc_uint(PEER_SESSION_OUTGOING_WINDOW),
    ]
    items[positions[field_name]] = wrong_field_value(wrong)
    stream.sendall(frame(0, begin_body_items(items)))
    note(f"{prefix} BEGIN_SENT {field_name}={wrong_field_text(wrong)}")
    drain_to_eof(stream)


def session_field_matrix(cert_file, key_file):
    """Seven sequential exchanges on one listener, each carrying exactly one
    wrong mandatory session field and reporting that exchange separately."""
    srv, port = listen_v4()
    note(f"READY {port}")
    context = server_context(cert_file, key_file)
    try:
        for index, name, kind, field_name, wrong in SESSION_FIELD_CASES:
            prefix = f"C2E {index} {name}"
            stream = accept_stream(srv, context, prefix)
            if stream is None:
                continue
            try:
                if kind == "flow":
                    flow_session_field_variant(stream, prefix, field_name,
                                               wrong)
                else:
                    begin_session_field_variant(stream, prefix, field_name,
                                                wrong)
            except (ssl.SSLEOFError, OSError, ValueError, IndexError) as exc:
                note(f"{prefix} PEER error:{type(exc).__name__}")
            finally:
                try:
                    stream.close()
                except OSError:
                    pass
    finally:
        srv.close()


MODES = {
    "amqp-exchange": amqp_exchange,
    "amqp-zero-credit": amqp_zero_credit,
    "amqp-zero-credit-stop": amqp_zero_credit_stop,
    "amqp-foreign-channel": amqp_foreign_channel,
    "amqp-begin-seven": amqp_begin_seven,
    "amqp-concurrent": amqp_concurrent,
    "amqp-window": amqp_window,
    "amqp-flow-missing-next-incoming": amqp_flow_missing_next_incoming,
    "amqp-flow-missing-delivery-count": amqp_flow_missing_delivery_count,
    "amqp-flow-string-credit": amqp_flow_string_credit,
    "amqp-outcome-settlement": amqp_outcome_settlement,
    "amqp-reverse-range": amqp_reverse_range,
    "amqp-fatal-handle": amqp_fatal_handle,
    "amqp-flow-handle-routing": flow_handle_routing,
    SESSION_FIELD_MATRIX_MODE: session_field_matrix,
}


def run(mode, cert_file, key_file):
    if mode in (SESSION_FIELD_MATRIX_MODE, "amqp-flow-handle-routing"):
        MODES[mode](cert_file, key_file)
        return
    stream = accept_tls(cert_file, key_file)
    if stream is None:
        return
    try:
        MODES[mode](stream)
    except (ssl.SSLEOFError, OSError, ValueError, IndexError) as exc:
        note(f"PEER error:{type(exc).__name__}")
    finally:
        try:
            stream.close()
        except OSError:
            pass


def main(argv):
    if len(argv) == 4 and argv[1] in MODES:
        run(argv[1], argv[2], argv[3])
        return 0
    note("PEER error=bad arguments")
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
