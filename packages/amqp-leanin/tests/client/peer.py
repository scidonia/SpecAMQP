#!/usr/bin/env python3
"""Independent loopback TLS peer for the AmqpLeanIn.Client contracts.

The compiled Lean caller owns every assertion; this peer performs the TLS and
AMQP/SASL server side, parses the caller's actual frames, and reports what it
observed on stdout, one flushed line per observation. It asserts nothing.

Every mode binds only 127.0.0.1 with an OS-assigned ephemeral port and reads the
fixed certificate/key fixtures ../channel/fixtures/trusted-leaf.pem and
../channel/fixtures/trusted-leaf-key.pem. Payloads are fixed here and in
ClientDriver.lean. Socket timeouts bound accept, setup, teardown, and deadlock;
no assertion depends on elapsed time, and nothing reaches a non-loopback
address or generates a certificate.

Report lines:
  READY <port>
  CONNECTION accepted | CONNECTION none
  HANDSHAKE ok | HANDSHAKE fail
  ERROR <detail>
  TEARDOWN eof | TEARDOWN closed | TEARDOWN timeout
  OUTBOUND <delivery-id> <delivery-tag-hex> <message-format> <data-hex> <other-sections>
  OUTBOUND parse-fail <detail>
  INBOUND <delivery-id> <delivery-tag-hex> <payload-hex>
  DISPOSITION role=<role> first=<first> last=<last> settled=<settled> state=<state> octets=<n>
  DISPOSITION_SENT role=<role> first=<first> last=<last> settled=<settled> state=<state>
  FLOW_SENT <field1> ... <field7>        (canonical field tokens: null/absent/str:x/int)
  FLOW <next-incoming-id> <incoming-window> <next-outgoing-id> <outgoing-window> <handle> <delivery-count> <link-credit> <drain>
  INITIAL_FLOW <same eight tokens> octets=<n>
  DRAIN_FLOW <same eight tokens> octets=<n> drain_flows=<n>
  CHECK octets=<n> dispositions=<n> transfers=<n> drain_flows=<n>
  SUMMARY transfers=<n> drain_flows=<n> dispositions=<n> octets=<n>
  CLOSE_HOLD events=<comma-list> dispositions=<n> octets=<n> (amqp-deferred adds transfers=<n>)
  CLOSE_FINAL events=<comma-list> dispositions=<n> octets=<n>
  FRAME <performative>
  SASL_INIT <mechanism> <initial-response-hex-or-->
  TRACE <comma-separated event list>
  EVENT <event> ...
  HEADER_RECEIVED <hex>
  BEFORE_CLOSE open | BEFORE_CLOSE eof
  FATAL_SENT handle=99 id=0 tag=00000000 data=<hex>
"""

import select
import socket
import ssl
import sys

CERT_FILE = "../channel/fixtures/trusted-leaf.pem"
KEY_FILE = "../channel/fixtures/trusted-leaf-key.pem"

ACCEPT_TIMEOUT = 20.0
SOCKET_TIMEOUT = 15.0
CHECK_SETTLE = 0.20

AMQP_HEADER = b"AMQP\x00\x01\x00\x00"
SASL_HEADER = b"AMQP\x03\x01\x00\x00"


def fixed_payload(size, mul, add):
    return bytes(((i * mul) + add) & 0xFF for i in range(size))


MSG_A = fixed_payload(41, 29, 7)
MSG_B = fixed_payload(67, 37, 19)
MSG_D = fixed_payload(23, 13, 3)
MSG_D0 = fixed_payload(19, 17, 5)
MSG_D1 = fixed_payload(31, 23, 11)
MSG_D2 = fixed_payload(43, 31, 13)
MSG_D3 = fixed_payload(59, 41, 17)
MSG_BAR1 = fixed_payload(17, 7, 1)
MSG_BAR2 = fixed_payload(29, 11, 2)
MSG_FATAL = fixed_payload(11, 3, 9)
MSG_EPOCH1 = fixed_payload(19, 17, 5)
MSG_EPOCH2 = fixed_payload(31, 23, 11)

SASL_PLAIN = "PLAIN"

# AMQP performative descriptor codes.
OPEN = 0x10
BEGIN = 0x11
ATTACH = 0x12
FLOW = 0x13
TRANSFER = 0x14
DISPOSITION = 0x15
DETACH = 0x16
END = 0x17
CLOSE = 0x18

AMQP_PERFORMATIVES = {
    OPEN: "open",
    BEGIN: "begin",
    ATTACH: "attach",
    FLOW: "flow",
    TRANSFER: "transfer",
    DISPOSITION: "disposition",
    DETACH: "detach",
    END: "end",
    CLOSE: "close",
}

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

DATA_DESCRIPTOR = 0x75
ACCEPTED_OUTCOME_CODE = 36
RELEASED_OUTCOME_CODE = 38
REJECTED_OUTCOME_CODE = 37

PEER_SENDER_HANDLE = 30
PEER_RECEIVER_HANDLE = 20
SENDER_INITIAL_DELIVERY_COUNT = 0
PEER_SESSION_INCOMING_WINDOW = 64
PEER_SESSION_OUTGOING_WINDOW = 64


def note(line):
    print(line, flush=True)


def close_quietly(*objs):
    for obj in objs:
        if obj is None:
            continue
        try:
            obj.close()
        except OSError:
            pass


# --- AMQP 1.0 value codec -------------------------------------------------
#
# Decoded values are tuples: ("null",), ("bool", b), ("int", n), ("str", s),
# ("sym", s), ("bin", b), ("list", [v...]), ("map", [...]), ("array", c, [...]),
# or ("described", descriptor, value).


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
    if code == 0x50 or code == 0x52:
        return ("int", _need(data, off, 1)), off + 1
    if code == 0x43:
        return ("int", 0), off
    if code == 0x60:
        return ("int", _need(data, off, 2)), off + 2
    if code == 0x70:
        return ("int", _need(data, off, 4)), off + 4
    if code == 0x80 or code == 0x53:
        return ("int", _need(data, off, 8) if code == 0x80 else _need(data, off, 1)), off + (8 if code == 0x80 else 1)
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


def bin_of(value):
    return value[1] if value and value[0] == "bin" else None


def field(items, index):
    if 0 < index <= len(items):
        return items[index - 1]
    return None


def field_canonical(items, index):
    value = field(items, index)
    if value is None:
        return "absent"
    kind = value[0]
    if kind == "null":
        return "null"
    if kind == "bool":
        return "true" if value[1] else "false"
    if kind == "int":
        return str(value[1])
    if kind == "str":
        return "str:" + value[1]
    if kind == "sym":
        return "sym:" + value[1]
    if kind == "bin":
        return "bin:" + value[1].hex()
    if kind == "list":
        return f"list:{len(value[1])}"
    if kind == "described":
        return "described:" + value_canonical(value[1]) + ":" + value_canonical(value[2])
    return str(value)


def value_canonical(value):
    kind = value[0]
    if kind == "null":
        return "null"
    if kind == "bool":
        return "true" if value[1] else "false"
    if kind == "int":
        return str(value[1])
    if kind in ("str", "sym"):
        return kind + ":" + value[1]
    if kind == "bin":
        return "bin:" + value[1].hex()
    if kind == "list":
        return f"list:{len(value[1])}"
    if kind == "described":
        return "described:" + value_canonical(value[1]) + ":" + value_canonical(value[2])
    return str(value)


def role_token(value):
    if value is None:
        return "absent"
    if value[0] == "null":
        return "null"
    bit = bool_of(value)
    if bit is True:
        return "receiver"
    if bit is False:
        return "sender"
    return value_canonical(value)


def bool_token(value):
    if value is None:
        return "absent"
    if value[0] == "null":
        return "null"
    bit = bool_of(value)
    if bit is True:
        return "true"
    if bit is False:
        return "false"
    return value_canonical(value)


def state_marker(value):
    if value is None or value[0] == "null":
        return "-"
    if value[0] == "described":
        code = int_of(value[1])
        body = value[2]
        if body[0] == "list":
            return f"described:{code}:list:{len(body[1])}"
        return f"described:{code}:{value_canonical(body)}"
    return value_canonical(value)


def accepted_state():
    return enc_described(ACCEPTED_OUTCOME_CODE, enc_list([]))


# --- Frames ---------------------------------------------------------------


def frame(channel, body, payload=b"", frame_type=0):
    content = body + payload
    return ((8 + len(content)).to_bytes(4, "big")
            + bytes([2, frame_type]) + channel.to_bytes(2, "big") + content)


def sasl_frame(body):
    return frame(0, body, b"", 1)


def open_body(container):
    return enc_described(OPEN, enc_list([enc_str(container)]))


def begin_body(next_outgoing, incoming, outgoing):
    return enc_described(BEGIN, enc_list([
        enc_null(), enc_uint(next_outgoing), enc_uint(incoming),
        enc_uint(outgoing)]))


def begin_body_items(items):
    return enc_described(BEGIN, enc_list(items))


def attach_body(name, handle, receiver_role, initial_delivery_count=None):
    items = [enc_str(name), enc_uint(handle), enc_bool(receiver_role)]
    if initial_delivery_count is not None:
        items += [enc_null()] * 6 + [enc_uint(initial_delivery_count)]
    return enc_described(ATTACH, enc_list(items))


def flow_body_items(items):
    return enc_described(FLOW, enc_list(items))


def flow_body(next_incoming, incoming, next_outgoing, outgoing, handle,
              delivery_count, link_credit, drain=None):
    items = [
        enc_uint(next_incoming), enc_uint(incoming), enc_uint(next_outgoing),
        enc_uint(outgoing), enc_uint(handle), enc_uint(delivery_count),
        enc_uint(link_credit),
    ]
    if drain is not None:
        items += [enc_null(), enc_bool(drain)]
    return flow_body_items(items)


def transfer_body(handle, delivery_id, tag, settled):
    return enc_described(TRANSFER, enc_list([
        enc_uint(handle), enc_uint(delivery_id), enc_bin(tag), enc_uint(0),
        enc_bool(settled)]))


def data_message(payload):
    return enc_described(DATA_DESCRIPTOR, enc_bin(payload))


def disposition_body_items(items):
    return enc_described(DISPOSITION, enc_list(items))


def accepted_state_items(code, empty_list=True):
    return enc_described(code, enc_list([]))


def parse_message_sections(payload):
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


def parse_content(content, table):
    if not content:
        return None, [], b""
    value, used = read_value(content, 0)
    if value[0] != "described":
        return None, [], content[used:]
    code = int_of(value[1])
    body = value[2]
    items = body[1] if body[0] == "list" else []
    name = table.get(code)
    return name, items, content[used:]


# --- Connection wrapper ---------------------------------------------------


class Conn:
    def __init__(self, stream, prefix=""):
        self.stream = stream
        self.stream.settimeout(SOCKET_TIMEOUT)
        self.prefix = prefix
        self.octets = 0
        self.events = []
        self.dispositions = []
        self.transfers = []
        self.flows = []
        self.drain_flows = 0

    def note(self, line):
        if self.prefix:
            note(self.prefix + line)
        else:
            note(line)

    def recv_exact(self, count):
        data = b""
        while len(data) < count:
            chunk = self.stream.recv(count - len(data))
            if not chunk:
                if data:
                    self.octets += len(data)
                return None
            data += chunk
        self.octets += len(data)
        return data

    def read_frame(self, table=None):
        if table is None:
            table = AMQP_PERFORMATIVES
        head = self.recv_exact(8)
        if head is None:
            return None
        if head[:4] == b"AMQP":
            raise ValueError("a protocol header arrived where a frame was due")
        size = int.from_bytes(head[0:4], "big")
        doff = head[4]
        frame_type = head[5]
        channel = int.from_bytes(head[6:8], "big")
        if size < 8:
            raise ValueError(f"frame header declares {size} octets")
        rest = self.recv_exact(size - 8)
        if rest is None:
            raise ValueError("frame body truncated")
        body_start = doff * 4 - 8
        if body_start < 0 or body_start > len(rest):
            raise ValueError("DOFF puts the body outside the frame")
        content = rest[body_start:]
        if frame_type == 1:
            use_table = SASL_PERFORMATIVES
        elif frame_type == 0:
            use_table = table
        else:
            raise ValueError(f"unexpected frame type {frame_type}")
        name, items, payload = parse_content(content, use_table)
        return {
            "channel": channel,
            "type": frame_type,
            "name": name,
            "fields": items,
            "payload": payload,
            "size": size,
        }

    def recv_available(self, timeout):
        if self.stream.pending() > 0:
            return True
        try:
            ready, _, _ = select.select([self.stream], [], [], timeout)
        except (OSError, ValueError):
            return False
        return bool(ready)

    def close(self):
        close_quietly(self.stream)


def listen_v4():
    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.bind(("127.0.0.1", 0))
    srv.listen(8)
    return srv, srv.getsockname()[1]


def server_context():
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    ctx.load_cert_chain(CERT_FILE, KEY_FILE)
    ctx.minimum_version = ssl.TLSVersion.TLSv1_2
    return ctx


def accept_tls(srv, ctx, prefix="", report_connection=True):
    srv.settimeout(ACCEPT_TIMEOUT)
    try:
        conn, _ = srv.accept()
    except socket.timeout:
        note("CONNECTION none")
        return None
    if report_connection:
        note(f"{prefix}CONNECTION accepted" if prefix else "CONNECTION accepted")
    conn.settimeout(SOCKET_TIMEOUT)
    try:
        stream = ctx.wrap_socket(conn, server_side=True)
    except Exception:
        note(f"{prefix}HANDSHAKE fail" if prefix else "HANDSHAKE fail")
        close_quietly(conn)
        return None
    if report_connection:
        note(f"{prefix}HANDSHAKE ok" if prefix else "HANDSHAKE ok")
    stream.settimeout(SOCKET_TIMEOUT)
    return Conn(stream, prefix)


# --- Generic frame handlers ----------------------------------------------


def report_transfer(conn, fr):
    fields = fr["fields"]
    delivery_id = int_of(field(fields, 2))
    tag = field(fields, 3)
    tag_hex = tag[1].hex() if tag and tag[0] == "bin" else "?"
    message_format = int_of(field(fields, 4))
    try:
        data, others = parse_message_sections(fr["payload"])
    except ValueError as exc:
        conn.note(f"OUTBOUND parse-fail {exc}")
        return None
    conn.note(f"OUTBOUND {delivery_id} {tag_hex} {message_format} {data.hex()} {others}")
    parsed = {
        "delivery_id": delivery_id,
        "tag": tag[1] if tag and tag[0] == "bin" else b"",
        "tag_hex": tag_hex,
        "format": message_format,
        "data": data,
        "others": others,
    }
    conn.transfers.append(parsed)
    return parsed


def disposition_fields_text(fields):
    role = role_token(field(fields, 1))
    first = field_canonical(fields, 2)
    last = field_canonical(fields, 3)
    settled = bool_token(field(fields, 4))
    state = state_marker(field(fields, 5))
    return f"role={role} first={first} last={last} settled={settled} state={state}"


def report_disposition(conn, fr):
    fields = fr["fields"]
    text = disposition_fields_text(fields)
    conn.note(f"DISPOSITION {text} octets={conn.octets}")
    parsed = {
        "role": role_token(field(fields, 1)),
        "first": field(fields, 2),
        "last": field(fields, 3),
        "settled": bool_token(field(fields, 4)),
        "state": state_marker(field(fields, 5)),
    }
    conn.dispositions.append(parsed)
    return parsed


def flow_fields_text(fields):
    parts = []
    for index in range(1, 8):
        value = int_of(field(fields, index))
        parts.append("-" if value is None else str(value))
    drain = bool_of(field(fields, 9))
    if drain is None:
        parts.append("-")
    else:
        parts.append("true" if drain else "false")
    return " ".join(parts)


def report_flow(conn, fr):
    fields = fr["fields"]
    text = flow_fields_text(fields)
    conn.note(f"FLOW {text}")
    drain = bool_of(field(fields, 9))
    conn.flows.append(fields)
    if drain is True:
        conn.drain_flows += 1
    return text


def flow_sent_text(items):
    return "FLOW_SENT " + " ".join(
        field_canonical(items, i) for i in range(1, 8))


def handle_frame(conn, fr):
    name = fr["name"]
    if name == "transfer":
        report_transfer(conn, fr)
    elif name == "disposition":
        report_disposition(conn, fr)
    elif name == "flow":
        report_flow(conn, fr)
    elif name in ("detach", "end", "close"):
        conn.events.append(name)
        conn.note(f"FRAME {name}")
    else:
        conn.note(f"FRAME {name}")


def read_until_eof(conn, report=True):
    try:
        while True:
            fr = conn.read_frame()
            if fr is None:
                conn.note("TEARDOWN eof")
                return "eof"
            if report:
                handle_frame(conn, fr)
    except ssl.SSLEOFError:
        conn.note("TEARDOWN closed")
        return "closed"
    except socket.timeout:
        conn.note("TEARDOWN timeout")
        return "timeout"
    except (OSError, ValueError) as exc:
        conn.note(f"TEARDOWN closed {type(exc).__name__}")
        return "closed"


def drain_silent(conn):
    try:
        while True:
            fr = conn.read_frame()
            if fr is None:
                return
    except (ssl.SSLEOFError, socket.timeout, OSError, ValueError):
        return


def drain_available(conn, timeout=CHECK_SETTLE):
    """Parse any frames already readable on the connection, reporting them."""
    parsed = 0
    first = True
    while True:
        if not conn.recv_available(timeout if first else 0.0):
            break
        first = False
        fr = conn.read_frame()
        if fr is None:
            break
        handle_frame(conn, fr)
        parsed += 1
    return parsed


def send_peer_transfer(conn, handle, delivery_id, tag, payload, settled=False):
    conn.stream.sendall(frame(
        0, transfer_body(handle, delivery_id, tag, settled),
        data_message(payload)))
    if not conn.prefix or True:
        conn.note(f"INBOUND {delivery_id} {tag.hex()} {payload.hex()}")


def send_peer_disposition(conn, role_receiver, first, last, settled, state):
    items = [enc_bool(role_receiver), enc_uint(first), enc_uint(last),
             enc_bool(settled)]
    if state is not None:
        items.append(state)
    conn.stream.sendall(frame(0, disposition_body_items(items)))
    role = "receiver" if role_receiver else "sender"
    settled_text = "true" if settled else "false"
    state_text = "-" if state is None else "described:36:list:0"
    conn.note(f"DISPOSITION_SENT role={role} first={first} last={last} "
              f"settled={settled_text} state={state_text}")


def send_peer_flow(conn, items, report=False):
    conn.stream.sendall(frame(0, flow_body_items(items)))
    if report:
        conn.note(flow_sent_text(items))


# --- AMQP handshake helpers ----------------------------------------------


def exchange_header(conn, expected=AMQP_HEADER):
    head = conn.recv_exact(8)
    if head is None:
        raise ValueError("protocol header absent")
    if head != expected:
        raise ValueError(f"protocol header differs: {head.hex()}")
    return head


def amqp_handshake(conn, next_outgoing=0, peer_credit=True, record=True):
    head = exchange_header(conn)
    if record:
        conn.events.append("header")
    conn.stream.sendall(AMQP_HEADER)
    opened = conn.read_frame()
    if opened is None or opened["name"] != "open":
        raise ValueError("open not received")
    if record:
        conn.events.append("open")
    conn.stream.sendall(frame(0, open_body("amqp-leanin-peer")))
    begun = conn.read_frame()
    if begun is None or begun["name"] != "begin":
        raise ValueError("begin not received")
    if record:
        conn.events.append("begin")
    conn.stream.sendall(frame(0, begin_body(
        next_outgoing, PEER_SESSION_INCOMING_WINDOW,
        PEER_SESSION_OUTGOING_WINDOW)))
    receiver_handle = None
    for _ in range(2):
        attached = conn.read_frame()
        if attached is None or attached["name"] != "attach":
            raise ValueError("attach not received")
        fields = attached["fields"]
        name = text_of(field(fields, 1))
        handle = int_of(field(fields, 2))
        role = bool_of(field(fields, 3))
        if record:
            conn.events.append(f"attach:{name}")
        if role is True:
            receiver_handle = handle
    conn.stream.sendall(frame(0, attach_body(
        "receive", PEER_SENDER_HANDLE, False, SENDER_INITIAL_DELIVERY_COUNT)))
    conn.stream.sendall(frame(0, attach_body(
        "send", PEER_RECEIVER_HANDLE, True)))
    if peer_credit:
        conn.stream.sendall(frame(0, flow_body(
            0, PEER_SESSION_INCOMING_WINDOW, 0, PEER_SESSION_OUTGOING_WINDOW,
            PEER_RECEIVER_HANDLE, 0, 8)))
    return receiver_handle


def read_until_name(conn, wanted, report=True):
    while True:
        fr = conn.read_frame()
        if fr is None:
            conn.note("TEARDOWN eof")
            return None
        if fr["name"] == wanted:
            return fr
        if fr["name"] == "flow":
            continue
        if report:
            handle_frame(conn, fr)


def read_until_flow(conn, wanted_handle=None):
    while True:
        fr = conn.read_frame()
        if fr is None:
            return None
        if fr["name"] == "flow":
            if wanted_handle is None or int_of(field(fr["fields"], 5)) == wanted_handle:
                return fr
            report_flow(conn, fr)
        elif fr["name"] == "transfer":
            report_transfer(conn, fr)
        elif fr["name"] == "disposition":
            report_disposition(conn, fr)


def read_until_disposition(conn):
    while True:
        fr = conn.read_frame()
        if fr is None:
            return None
        if fr["name"] == "disposition":
            return fr
        if fr["name"] == "transfer":
            report_transfer(conn, fr)
        elif fr["name"] == "flow":
            report_flow(conn, fr)
        elif fr["name"] in ("detach", "end", "close"):
            handle_frame(conn, fr)


def stdin_line():
    line = sys.stdin.readline()
    if not line:
        return None
    return line.strip()


def wait_stdin():
    line = stdin_line()
    if line is None:
        return ""
    return line


# --- Modes ----------------------------------------------------------------


def mode_amqp_exchange(conn):
    amqp_handshake(conn)
    transfer = read_until_name(conn, "transfer")
    if transfer is None:
        return
    parsed = report_transfer(conn, transfer)
    if parsed is None:
        return
    if wait_stdin() != "SETTLE":
        conn.note("ERROR expected SETTLE")
        return
    send_peer_disposition(conn, True, parsed["delivery_id"],
                          parsed["delivery_id"], True, accepted_state())
    send_peer_transfer(conn, PEER_SENDER_HANDLE, 0, b"\x00\x00\x00\x00", MSG_B)
    while True:
        fr = conn.read_frame()
        if fr is None:
            break
        if fr["name"] == "disposition":
            report_disposition(conn, fr)
            break
        handle_frame(conn, fr)
    read_until_eof(conn)


def mode_amqp_hold_command(conn):
    amqp_handshake(conn)
    transfer = read_until_name(conn, "transfer")
    if transfer is None:
        return
    if report_transfer(conn, transfer) is None:
        return
    if wait_stdin() != "RELEASE":
        conn.note("ERROR expected RELEASE")
        return
    send_peer_transfer(conn, PEER_SENDER_HANDLE, 0, b"\x00\x00\x00\x00", MSG_B)
    while True:
        fr = conn.read_frame()
        if fr is None:
            break
        if fr["name"] == "disposition":
            report_disposition(conn, fr)
            break
        handle_frame(conn, fr)
    read_until_eof(conn)


def mode_amqp_hold_drain(conn):
    receiver_handle = amqp_handshake(conn)
    flow = read_until_flow(conn, receiver_handle)
    if flow is None:
        return
    conn.note(f"INITIAL_FLOW {flow_fields_text(flow['fields'])} octets={conn.octets}")
    drain = read_until_flow(conn, receiver_handle)
    if drain is None:
        return
    conn.drain_flows += 1
    conn.flows.append(drain["fields"])
    conn.note(f"DRAIN_FLOW {flow_fields_text(drain['fields'])} "
              f"octets={conn.octets} drain_flows={conn.drain_flows}")
    if wait_stdin() != "RELEASE":
        conn.note("ERROR expected RELEASE")
        return
    send_peer_transfer(conn, PEER_SENDER_HANDLE, 0, b"\x00\x00\x00\x00", MSG_D)
    read_until_eof(conn)


def mode_amqp_concurrent(conn):
    amqp_handshake(conn)
    for _ in range(2):
        transfer = read_until_name(conn, "transfer")
        if transfer is None:
            return
        if report_transfer(conn, transfer) is None:
            return
    read_until_eof(conn)


def mode_amqp_gated_flush(conn):
    head = exchange_header(conn)
    conn.events = ["header"]
    conn.note(f"EVENT header hex={head.hex()}")
    conn.stream.sendall(AMQP_HEADER)
    conn.stream.sendall(frame(0, open_body("amqp-leanin-peer")))
    conn.stream.sendall(frame(0, begin_body(
        0, PEER_SESSION_INCOMING_WINDOW, PEER_SESSION_OUTGOING_WINDOW)))
    conn.stream.sendall(frame(0, attach_body(
        "receive", PEER_SENDER_HANDLE, False, SENDER_INITIAL_DELIVERY_COUNT)))
    conn.stream.sendall(frame(0, attach_body(
        "send", PEER_RECEIVER_HANDLE, True)))
    conn.stream.sendall(frame(0, flow_body(
        0, PEER_SESSION_INCOMING_WINDOW, 0, PEER_SESSION_OUTGOING_WINDOW,
        PEER_RECEIVER_HANDLE, 0, 8)))

    def event(line):
        conn.events.append(line)
        conn.note(f"EVENT {line}")

    opened = conn.read_frame()
    container = text_of(field(opened["fields"], 1))
    event(f"open container={container}")
    begun = conn.read_frame()
    event(f"begin channel={begun['channel']}")
    receiver_handle = None
    for _ in range(2):
        attached = conn.read_frame()
        fields = attached["fields"]
        name = text_of(field(fields, 1))
        handle = int_of(field(fields, 2))
        role = role_token(field(fields, 3))
        delivery_count = field_canonical(fields, 10)
        if role == "receiver":
            receiver_handle = handle
        event(f"attach name={name} role={role} "
              f"initial-delivery-count={delivery_count}")
    fr = conn.read_frame()
    if fr is None or fr["name"] != "flow":
        conn.note("ERROR expected receiver flow")
        return
    event(f"receiver_flow {flow_fields_text(fr['fields'])}")
    transfer = conn.read_frame()
    if transfer is None or transfer["name"] != "transfer":
        conn.note("ERROR expected transfer")
        return
    fields = transfer["fields"]
    out_id = int_of(field(fields, 2))
    out_tag = field(fields, 3)
    out_tag_hex = out_tag[1].hex() if out_tag and out_tag[0] == "bin" else "?"
    out_fmt = int_of(field(fields, 4))
    try:
        out_data, out_others = parse_message_sections(transfer["payload"])
    except ValueError as exc:
        conn.note(f"OUTBOUND parse-fail {exc}")
        return
    parsed = {
        "delivery_id": out_id,
        "tag": out_tag[1] if out_tag and out_tag[0] == "bin" else b"",
        "tag_hex": out_tag_hex,
        "format": out_fmt,
        "data": out_data,
        "others": out_others,
    }
    event(f"transfer id={parsed['delivery_id']} tag={parsed['tag_hex']} "
          f"format={parsed['format']} data={parsed['data'].hex()} "
          f"others={parsed['others']}")
    if wait_stdin() != "RELEASE":
        conn.note("ERROR expected RELEASE")
        return
    conn.stream.sendall(frame(
        0, transfer_body(PEER_SENDER_HANDLE, 0, b"\x00\x00\x00\x00", False),
        data_message(MSG_B)))
    conn.note(f"EVENT inbound id=0 tag=00000000 data={MSG_B.hex()}")
    fr = conn.read_frame()
    if fr is None or fr["name"] != "disposition":
        conn.note("ERROR expected disposition")
        return
    df = fr["fields"]
    event(f"disposition {disposition_fields_text(df)}")
    conn.note("TRACE_COMPLETE")
    drain_silent(conn)


def mode_amqp_threshold(srv, ctx):
    for index in (1, 2):
        prefix = f"E{index} "
        conn = accept_tls(srv, ctx, prefix=prefix, report_connection=False)
        if conn is None:
            return
        try:
            amqp_handshake(conn, record=True)
            transfer = None
            while transfer is None:
                fr = conn.read_frame()
                if fr is None:
                    return
                if fr["name"] == "flow":
                    if bool_of(field(fr["fields"], 9)) is True:
                        conn.drain_flows += 1
                    conn.events.append("receiver_flow")
                elif fr["name"] == "transfer":
                    transfer = fr
                else:
                    handle_frame(conn, fr)
            fields = transfer["fields"]
            delivery_id = int_of(field(fields, 2))
            tag = field(fields, 3)
            tag_hex = tag[1].hex() if tag and tag[0] == "bin" else "?"
            message_format = int_of(field(fields, 4))
            try:
                data, others = parse_message_sections(transfer["payload"])
            except ValueError as exc:
                conn.note(f"OUTBOUND parse-fail {exc}")
                return
            parsed = {
                "delivery_id": delivery_id,
                "tag": tag[1] if tag and tag[0] == "bin" else b"",
                "tag_hex": tag_hex,
                "format": message_format,
                "data": data,
                "others": others,
            }
            conn.transfers.append(parsed)
            conn.events.append("transfer")
            conn.note("TRANSFER " + " ".join(
                pipe for pipe in [
                    f"id={parsed['delivery_id']}",
                    f"tag={parsed['tag_hex']}",
                    f"format={parsed['format']}",
                    f"data={parsed['data'].hex()}",
                    f"others={parsed['others']}"]))
            conn.note("FRAMES " + ",".join(conn.events))
            conn.note(f"APP_OCTETS {conn.octets}")
            drain_silent(conn)
        finally:
            conn.close()


def run_close_inflight(conn, disposition_control=False):
    head = exchange_header(conn)
    conn.stream.sendall(AMQP_HEADER)
    opened = conn.read_frame()
    conn.stream.sendall(frame(0, open_body("amqp-leanin-peer")))
    begun = conn.read_frame()
    conn.stream.sendall(frame(0, begin_body(
        0, PEER_SESSION_INCOMING_WINDOW, PEER_SESSION_OUTGOING_WINDOW)))
    for _ in range(2):
        conn.read_frame()
    flight = (
        frame(0, attach_body(
            "receive", PEER_SENDER_HANDLE, False, SENDER_INITIAL_DELIVERY_COUNT))
        + frame(0, attach_body("send", PEER_RECEIVER_HANDLE, True))
        + frame(0, flow_body(
            0, PEER_SESSION_INCOMING_WINDOW, 0, PEER_SESSION_OUTGOING_WINDOW,
            PEER_RECEIVER_HANDLE, 0, 8))
        + frame(0, transfer_body(
            PEER_SENDER_HANDLE, 0, b"\x00\x00\x00\x00", False),
            data_message(MSG_D)))
    conn.stream.sendall(flight)
    conn.note(f"INBOUND 0 00000000 {MSG_D.hex()}")
    close_events = []
    while True:
        fr = conn.read_frame()
        if fr is None:
            conn.note("TEARDOWN eof")
            return
        name = fr["name"]
        if name == "transfer":
            report_transfer(conn, fr)
        elif name == "disposition":
            report_disposition(conn, fr)
        elif name == "flow":
            pass
        elif name in ("detach", "end", "close"):
            close_events.append(name)
            if name == "close":
                break
        else:
            handle_frame(conn, fr)
    conn.note(f"CLOSE_HOLD events={','.join(close_events)} "
              f"dispositions={len(conn.dispositions)} octets={conn.octets}")
    if disposition_control:
        read_until_eof(conn, report=False)
        return
    if wait_stdin() != "RELEASE":
        conn.note("ERROR expected RELEASE")
        return
    extra_events = []
    try:
        while True:
            fr = conn.read_frame()
            if fr is None:
                break
            if fr["name"] in ("detach", "end", "close"):
                extra_events.append(fr["name"])
            elif fr["name"] == "transfer":
                report_transfer(conn, fr)
            elif fr["name"] == "disposition":
                report_disposition(conn, fr)
            elif fr["name"] == "flow":
                report_flow(conn, fr)
    except (ssl.SSLEOFError, OSError, ValueError):
        pass
    conn.note(f"CLOSE_FINAL events={','.join(close_events + extra_events)} "
              f"dispositions={len(conn.dispositions)} octets={conn.octets}")
    conn.note("TEARDOWN eof")


def mode_amqp_close_inflight(conn):
    run_close_inflight(conn, disposition_control=False)


def mode_amqp_close_disposition_control(conn):
    run_close_inflight(conn, disposition_control=True)


def mode_amqp_deferred(conn):
    amqp_handshake(conn, record=False)
    deliveries = [
        (0, MSG_D0, b"\x00\x00\x00\x00"),
        (1, MSG_D1, b"\x00\x00\x00\x01"),
        (2, MSG_D2, b"\x00\x00\x00\x02"),
        (3, MSG_D3, b"\x00\x00\x00\x03"),
    ]
    for delivery_id, payload, tag in deliveries:
        send_peer_transfer(conn, PEER_SENDER_HANDLE, delivery_id, tag, payload)
    checked = False
    while True:
        fr = conn.read_frame()
        if fr is None:
            conn.note("TEARDOWN eof")
            return
        name = fr["name"]
        if name == "disposition":
            report_disposition(conn, fr)
            if len(conn.dispositions) == 3 and not checked:
                if wait_stdin() != "CHECK":
                    conn.note("ERROR expected CHECK")
                    return
                parse_extra = drain_available(conn, CHECK_SETTLE)
                _ = parse_extra
                conn.note(f"CHECK octets={conn.octets} "
                          f"dispositions={len(conn.dispositions)} "
                          f"transfers={len(conn.transfers)} "
                          f"drain_flows={conn.drain_flows}")
                checked = True
        elif name == "transfer":
            report_transfer(conn, fr)
        elif name == "flow":
            pass
        elif name in ("detach", "end", "close"):
            conn.events.append(name)
            if name == "close":
                break
        else:
            handle_frame(conn, fr)
    conn.note(f"CLOSE_HOLD events={','.join(conn.events)} "
              f"dispositions={len(conn.dispositions)} "
              f"transfers={len(conn.transfers)} octets={conn.octets}")
    read_until_eof(conn, report=False)


def mode_amqp_epoch_pair(srv, ctx):
    conns = []
    for label, payload in (("C1 ", MSG_EPOCH1), ("C2 ", MSG_EPOCH2)):
        conn = accept_tls(srv, ctx, prefix=label, report_connection=False)
        if conn is None:
            return
        head = exchange_header(conn)
        conn.stream.sendall(AMQP_HEADER)
        conn.read_frame()
        conn.stream.sendall(frame(0, open_body("amqp-leanin-peer")))
        conn.read_frame()
        conn.stream.sendall(frame(0, begin_body(
            0, PEER_SESSION_INCOMING_WINDOW, PEER_SESSION_OUTGOING_WINDOW)))
        receiver_handle = None
        for _ in range(2):
            attached = conn.read_frame()
            if attached["name"] == "attach" and bool_of(field(attached["fields"], 3)) is True:
                receiver_handle = int_of(field(attached["fields"], 2))
        flight = (
            frame(0, attach_body(
                "receive", PEER_SENDER_HANDLE, False, SENDER_INITIAL_DELIVERY_COUNT))
            + frame(0, attach_body("send", PEER_RECEIVER_HANDLE, True))
            + frame(0, flow_body(
                0, PEER_SESSION_INCOMING_WINDOW, 0, PEER_SESSION_OUTGOING_WINDOW,
                PEER_RECEIVER_HANDLE, 0, 8))
            + frame(0, transfer_body(
                PEER_SENDER_HANDLE, 0, b"\x00\x00\x00\x00", False),
                data_message(payload)))
        conn.stream.sendall(flight)
        read_until_flow(conn, receiver_handle)
        conn.note(f"INBOUND 0 00000000 {payload.hex()}")
        conn.note("READY")
        conns.append(conn)
    while True:
        line = stdin_line()
        if line is None:
            break
        parts = line.split()
        if len(parts) == 2 and parts[0] == "CHECK" and parts[1] in ("C1", "C2"):
            conn = conns[0] if parts[1] == "C1" else conns[1]
            drain_available(conn, CHECK_SETTLE)
            conn.note(f"CHECK octets={conn.octets} "
                      f"dispositions={len(conn.dispositions)} "
                      f"transfers={len(conn.transfers)}")
        elif len(parts) == 2 and parts[0] == "READ" and parts[1] in ("C1", "C2"):
            conn = conns[0] if parts[1] == "C1" else conns[1]
            fr = conn.read_frame()
            if fr is None:
                conn.note("TEARDOWN eof")
            else:
                handle_frame(conn, fr)
        elif parts == ["FINISH"]:
            for conn in conns:
                read_until_eof(conn, report=True)
            counts = " ".join(
                f"C{index + 1}_dispositions={len(conn.dispositions)}"
                for index, conn in enumerate(conns))
            note(f"FINISH done {counts}")
            break
        else:
            note(f"ERROR unknown control {line}")
            break
    for conn in conns:
        conn.close()


def run_sasl_exchange(conn, reject):
    head = exchange_header(conn, SASL_HEADER)
    trace = ["sasl-header"]
    conn.stream.sendall(SASL_HEADER)
    conn.stream.sendall(sasl_frame(enc_described(
        SASL_MECHANISMS, enc_list([enc_sym(SASL_PLAIN)]))))
    trace.append("sasl-mechanisms")
    fr = conn.read_frame()
    if fr is None or fr["name"] != "sasl-init":
        conn.note("ERROR expected sasl-init")
        return trace, False
    fields = fr["fields"]
    mechanism = text_of(field(fields, 1))
    initial = field(fields, 2)
    initial_hex = initial[1].hex() if initial and initial[0] == "bin" else "-"
    conn.note(f"SASL_INIT {mechanism} {initial_hex}")
    trace.append("sasl-init")
    code = 1 if reject else 0
    conn.stream.sendall(sasl_frame(enc_described(
        SASL_OUTCOME, enc_list([enc_ubyte(code)]))))
    trace.append("sasl-outcome")
    if reject:
        return trace, False
    return trace, True


def sasl_amqp_ok(conn):
    trace, ok = run_sasl_exchange(conn, False)
    if not ok:
        conn.note("ERROR sasl exchange failed")
        return
    head = exchange_header(conn)
    trace.append("amqp-header")
    conn.stream.sendall(AMQP_HEADER)
    opened = conn.read_frame()
    if opened is None or opened["name"] != "open":
        conn.note("ERROR expected open")
        return
    trace.append("amqp-open")
    conn.note("TRACE " + ",".join(trace))
    conn.stream.sendall(frame(0, open_body("amqp-leanin-peer")))
    begun = conn.read_frame()
    conn.stream.sendall(frame(0, begin_body(
        0, PEER_SESSION_INCOMING_WINDOW, PEER_SESSION_OUTGOING_WINDOW)))
    for _ in range(2):
        conn.read_frame()
    conn.stream.sendall(frame(0, attach_body(
        "receive", PEER_SENDER_HANDLE, False, SENDER_INITIAL_DELIVERY_COUNT)))
    conn.stream.sendall(frame(0, attach_body(
        "send", PEER_RECEIVER_HANDLE, True)))
    conn.stream.sendall(frame(0, flow_body(
        0, PEER_SESSION_INCOMING_WINDOW, 0, PEER_SESSION_OUTGOING_WINDOW,
        PEER_RECEIVER_HANDLE, 0, 8)))
    transfer = read_until_name(conn, "transfer")
    if transfer is None:
        return
    parsed = report_transfer(conn, transfer)
    if parsed is None:
        return
    send_peer_disposition(conn, True, parsed["delivery_id"],
                          parsed["delivery_id"], True, accepted_state())
    send_peer_transfer(conn, PEER_SENDER_HANDLE, 0, b"\x00\x00\x00\x00", MSG_B)
    fr = read_until_name(conn, "disposition")
    if fr is not None:
        report_disposition(conn, fr)
    read_until_eof(conn)


class BytesInput:
    """In-memory byte stream for parsing buffered post-SASL bytes."""

    def __init__(self, data):
        self.data = data
        self.pos = 0

    def settimeout(self, timeout):
        pass

    def recv(self, count):
        chunk = self.data[self.pos:self.pos + count]
        self.pos += len(chunk)
        return chunk


def detect_amqp_open(data):
    """Detect an AMQP protocol header and Open using the handshake parser.

    Uses the same AMQP_HEADER constant and Conn.read_frame parser that AC9 and
    AC11 rely on for their positive amqp-header/amqp-open trace.
    """
    header = 0
    body = data
    if body.startswith(AMQP_HEADER):
        header = 1
        body = body[len(AMQP_HEADER):]
    elif body[:4] == b"AMQP":
        header = 1
        body = b""
    opened = 0
    if body:
        probe = Conn(BytesInput(body))
        try:
            fr = probe.read_frame()
            if fr is not None and fr["name"] == "open":
                opened = 1
        except Exception:
            opened = 0
    return header, opened


def sasl_amqp_reject(conn):
    trace, _ = run_sasl_exchange(conn, True)
    conn.note("TRACE " + ",".join(trace))
    after = b""
    try:
        while True:
            chunk = conn.stream.recv(4096)
            if not chunk:
                break
            after += chunk
    except socket.timeout:
        header, opened = detect_amqp_open(after)
        conn.note(f"AMQP_AFTER octets={len(after)} "
                  f"amqp_header={header} amqp_open={opened}")
        conn.note("TEARDOWN timeout")
        return
    except (ssl.SSLEOFError, OSError):
        header, opened = detect_amqp_open(after)
        conn.note(f"AMQP_AFTER octets={len(after)} "
                  f"amqp_header={header} amqp_open={opened}")
        conn.note("TEARDOWN eof")
        return
    header, opened = detect_amqp_open(after)
    conn.note(f"AMQP_AFTER octets={len(after)} "
              f"amqp_header={header} amqp_open={opened}")
    conn.note("TEARDOWN eof")


def amqp_no_sasl(conn):
    head = exchange_header(conn)
    trace = ["amqp-header"]
    conn.note(f"FIRST_BYTES {head.hex()}")
    conn.stream.sendall(AMQP_HEADER)
    opened = conn.read_frame()
    if opened is None or opened["name"] != "open":
        conn.note("ERROR expected open")
        return
    trace.append("amqp-open")
    conn.note("TRACE " + ",".join(trace))
    conn.stream.sendall(frame(0, open_body("amqp-leanin-peer")))
    conn.read_frame()
    conn.stream.sendall(frame(0, begin_body(
        0, PEER_SESSION_INCOMING_WINDOW, PEER_SESSION_OUTGOING_WINDOW)))
    for _ in range(2):
        conn.read_frame()
    conn.stream.sendall(frame(0, attach_body(
        "receive", PEER_SENDER_HANDLE, False, SENDER_INITIAL_DELIVERY_COUNT)))
    conn.stream.sendall(frame(0, attach_body(
        "send", PEER_RECEIVER_HANDLE, True)))
    conn.stream.sendall(frame(0, flow_body(
        0, PEER_SESSION_INCOMING_WINDOW, 0, PEER_SESSION_OUTGOING_WINDOW,
        PEER_RECEIVER_HANDLE, 0, 8)))
    transfer = read_until_name(conn, "transfer")
    if transfer is None:
        return
    parsed = report_transfer(conn, transfer)
    if parsed is None:
        return
    send_peer_disposition(conn, True, parsed["delivery_id"],
                          parsed["delivery_id"], True, accepted_state())
    send_peer_transfer(conn, PEER_SENDER_HANDLE, 0, b"\x00\x00\x00\x00", MSG_B)
    while True:
        fr = conn.read_frame()
        if fr is None:
            break
        if fr["name"] == "disposition":
            report_disposition(conn, fr)
            break
        handle_frame(conn, fr)
    read_until_eof(conn)


def setup_for_flow_case(conn):
    head = conn.recv_exact(8)
    if head != AMQP_HEADER:
        raise ValueError("protocol header")
    conn.stream.sendall(AMQP_HEADER)
    opened = conn.read_frame()
    if opened is None or opened["name"] != "open":
        raise ValueError("open")
    conn.stream.sendall(frame(0, open_body("amqp-leanin-peer")))
    begun = conn.read_frame()
    if begun is None or begun["name"] != "begin":
        raise ValueError("begin")
    conn.stream.sendall(frame(0, begin_body(
        0, PEER_SESSION_INCOMING_WINDOW, PEER_SESSION_OUTGOING_WINDOW)))
    for _ in range(2):
        attached = conn.read_frame()
        if attached is None or attached["name"] != "attach":
            raise ValueError("attach")
    conn.stream.sendall(frame(0, attach_body(
        "receive", PEER_SENDER_HANDLE, False, SENDER_INITIAL_DELIVERY_COUNT)))
    conn.stream.sendall(frame(0, attach_body(
        "send", PEER_RECEIVER_HANDLE, True)))


FLOW_MATRIX = [
    (1, "missing-next-incoming-id", 1, enc_null(), "null"),
    (2, "missing-next-outgoing-id", 3, enc_null(), "null"),
    (3, "missing-incoming-window", 2, enc_null(), "null"),
    (4, "missing-outgoing-window", 4, enc_null(), "null"),
    (5, "string-next-outgoing-id", 3, enc_str("64"), "str:64"),
    (6, "string-handle", 5, enc_str("20"), "str:20"),
    (7, "unknown-handle", 5, enc_uint(99), "99"),
    (8, "handle-unset-with-link-fields", 5, enc_null(), "null"),
    (9, "missing-delivery-count", 6, enc_null(), "null"),
    (10, "string-link-credit", 7, enc_str("8"), "str:8"),
    (11, "valid", None, None, None),
]


def mode_amqp_flow_matrix(srv, ctx):
    for index, name, position, replacement, canonical in FLOW_MATRIX:
        prefix = f"CASE {index} {name} "
        conn = accept_tls(srv, ctx, prefix=prefix, report_connection=False)
        if conn is None:
            return
        try:
            setup_for_flow_case(conn)
            items = [
                enc_uint(0), enc_uint(PEER_SESSION_INCOMING_WINDOW),
                enc_uint(0), enc_uint(PEER_SESSION_OUTGOING_WINDOW),
                enc_uint(PEER_RECEIVER_HANDLE), enc_uint(0), enc_uint(8),
            ]
            if position is not None:
                items[position - 1] = replacement
            conn.stream.sendall(frame(0, flow_body_items(items)))
            tokens = ["0", "64", "0", "64", "20", "0", "8"]
            if position is not None:
                tokens[position - 1] = canonical
            conn.note("FLOW_SENT " + " ".join(tokens))
            drain_silent(conn)
        except (ssl.SSLEOFError, OSError, ValueError, IndexError) as exc:
            conn.note(f"PEER error:{type(exc).__name__}")
        finally:
            conn.close()


def mode_amqp_begin_matrix(srv, ctx):
    # Exchange 1: peer Begin with next-outgoing-id unset.
    conn = accept_tls(srv, ctx, report_connection=False)
    if conn is None:
        return
    try:
        exchange_header(conn)
        conn.stream.sendall(AMQP_HEADER)
        conn.read_frame()
        conn.stream.sendall(frame(0, open_body("amqp-leanin-peer")))
        conn.read_frame()
        items = [
            enc_null(), enc_null(), enc_uint(PEER_SESSION_INCOMING_WINDOW),
            enc_uint(PEER_SESSION_OUTGOING_WINDOW),
        ]
        conn.stream.sendall(frame(0, begin_body_items(items)))
        conn.note("EXCHANGE 1 BEGIN_SENT "
                  "next-outgoing-id=null incoming-window=64 outgoing-window=64")
        drain_silent(conn)
    except (ssl.SSLEOFError, OSError, ValueError) as exc:
        conn.note(f"PEER error:{type(exc).__name__}")
    finally:
        conn.close()

    # Exchange 2: valid Begin next-outgoing-id=7 and receiver Flow binding.
    conn = accept_tls(srv, ctx, report_connection=False)
    if conn is None:
        return
    try:
        exchange_header(conn)
        conn.stream.sendall(AMQP_HEADER)
        conn.read_frame()
        conn.stream.sendall(frame(0, open_body("amqp-leanin-peer")))
        conn.read_frame()
        conn.stream.sendall(frame(0, begin_body(
            7, PEER_SESSION_INCOMING_WINDOW, PEER_SESSION_OUTGOING_WINDOW)))
        conn.note("EXCHANGE 2 BEGIN_SENT "
                  "next-outgoing-id=7 incoming-window=64 outgoing-window=64")
        receiver_handle = None
        for _ in range(2):
            attached = conn.read_frame()
            fields = attached["fields"]
            name = text_of(field(fields, 1))
            handle = int_of(field(fields, 2))
            role = bool_of(field(fields, 3))
            if role is True:
                receiver_handle = handle
        conn.stream.sendall(frame(0, attach_body(
            "receive", PEER_SENDER_HANDLE, False,
            SENDER_INITIAL_DELIVERY_COUNT)))
        conn.stream.sendall(frame(0, attach_body(
            "send", PEER_RECEIVER_HANDLE, True)))
        conn.stream.sendall(frame(0, flow_body(
            0, PEER_SESSION_INCOMING_WINDOW, 0,
            PEER_SESSION_OUTGOING_WINDOW, PEER_RECEIVER_HANDLE, 0, 8)))
        flow = read_until_flow(conn, receiver_handle)
        if flow is not None:
            conn.note(f"EXCHANGE 2 RECEIVER_FLOW "
                      f"{flow_fields_text(flow['fields'])}")
        drain_silent(conn)
    except (ssl.SSLEOFError, OSError, ValueError) as exc:
        conn.note(f"PEER error:{type(exc).__name__}")
    finally:
        conn.close()


DISPOSITION_MATRIX = [
    (1, "reverse-range",
     [enc_bool(True), enc_uint(1), enc_uint(0), enc_bool(True)],
     "receiver", "1", "0", "-"),
    (2, "missing-role",
     [enc_null(), enc_uint(0), enc_uint(0), enc_bool(True)],
     "null", "0", "0", "-"),
    (3, "missing-first",
     [enc_bool(True), enc_null(), enc_uint(0), enc_bool(True)],
     "receiver", "null", "0", "-"),
    (4, "string-last",
     [enc_bool(True), enc_uint(0), enc_str("0"), enc_bool(True)],
     "receiver", "0", "str:0", "-"),
]


def mode_amqp_disposition_matrix(srv, ctx):
    for index, name, items, role_tok, first_tok, last_tok, state_tok in DISPOSITION_MATRIX:
        prefix = f"CASE {index} {name} "
        conn = accept_tls(srv, ctx, prefix=prefix, report_connection=False)
        if conn is None:
            return
        try:
            receiver_handle = amqp_handshake(conn, record=False)
            read_until_flow(conn, receiver_handle)
            if wait_stdin() != "GO":
                conn.note("ERROR expected GO")
                drain_silent(conn)
                continue
            conn.stream.sendall(frame(0, disposition_body_items(items)))
            conn.note(f"DISPOSITION_SENT role={role_tok} first={first_tok} "
                      f"last={last_tok} settled=true state={state_tok}")
            conn.stream.sendall(frame(
                0, transfer_body(PEER_SENDER_HANDLE, 0, b"\x00\x00\x00\x00", False),
                data_message(MSG_B)))
            conn.note(f"INBOUND 0 00000000 {MSG_B.hex()}")
            drain_silent(conn)
        except (ssl.SSLEOFError, OSError, ValueError) as exc:
            conn.note(f"PEER error:{type(exc).__name__}")
        finally:
            conn.close()

    # Control exchange.
    prefix = "CASE 5 control "
    conn = accept_tls(srv, ctx, prefix=prefix, report_connection=False)
    if conn is None:
        return
    try:
        receiver_handle = amqp_handshake(conn, record=False)
        read_until_flow(conn, receiver_handle)
        if wait_stdin() != "GO":
            conn.note("ERROR expected GO")
            drain_silent(conn)
            return
        fr = conn.read_frame()
        if fr is None or fr["name"] != "transfer":
            conn.note("ERROR expected transfer")
            drain_silent(conn)
            return
        parsed = report_transfer(conn, fr)
        if parsed is None:
            return
        delivery_id = parsed["delivery_id"]
        conn.stream.sendall(frame(0, disposition_body_items([
            enc_bool(True), enc_uint(delivery_id), enc_uint(delivery_id),
            enc_bool(True), accepted_state()])))
        conn.note("DISPOSITION_SENT "
                  f"role=receiver first={delivery_id} last={delivery_id} "
                  "settled=true state=described:36:list:0")
        conn.stream.sendall(frame(
            0, transfer_body(PEER_SENDER_HANDLE, 0, b"\x00\x00\x00\x00", False),
            data_message(MSG_B)))
        conn.note(f"INBOUND 0 00000000 {MSG_B.hex()}")
        drain_silent(conn)
    except (ssl.SSLEOFError, OSError, ValueError) as exc:
        conn.note(f"PEER error:{type(exc).__name__}")
    finally:
        conn.close()


def mode_amqp_fatal_handle(conn):
    receiver_handle = amqp_handshake(conn, record=False)
    read_until_flow(conn, receiver_handle)
    if wait_stdin() != "FATAL":
        conn.note("ERROR expected FATAL")
        return
    conn.stream.sendall(frame(
        0, transfer_body(99, 0, b"\x00\x00\x00\x00", False),
        data_message(MSG_FATAL)))
    conn.note(f"FATAL_SENT handle=99 id=0 tag=00000000 data={MSG_FATAL.hex()}")
    if wait_stdin() != "STILL_OPEN":
        conn.note("ERROR expected STILL_OPEN")
        return
    early = False
    try:
        if conn.recv_available(CHECK_SETTLE):
            chunk = conn.stream.recv(4096)
            if chunk == b"":
                early = True
            elif chunk:
                conn.note(f"EARLY_BYTES {chunk.hex()}")
    except (ssl.SSLEOFError, OSError):
        early = True
    conn.note("BEFORE_CLOSE eof" if early else "BEFORE_CLOSE open")
    if wait_stdin() != "AFTER_CLOSE":
        conn.note("ERROR expected AFTER_CLOSE")
        return
    try:
        while True:
            chunk = conn.stream.recv(4096)
            if not chunk:
                conn.note("TEARDOWN eof")
                return
    except socket.timeout:
        conn.note("TEARDOWN timeout")
    except (ssl.SSLEOFError, OSError):
        conn.note("TEARDOWN eof")


def mode_amqp_outcome_settlement(conn):
    amqp_handshake(conn, record=False)
    for _ in range(2):
        transfer = read_until_name(conn, "transfer")
        if transfer is None:
            return
        if report_transfer(conn, transfer) is None:
            return
    if wait_stdin() != "STATE":
        conn.note("ERROR expected STATE")
        return
    conn.stream.sendall(frame(0, disposition_body_items([
        enc_bool(True), enc_uint(0), enc_uint(0), enc_bool(False),
        accepted_state()])))
    conn.note("DISPOSITION_SENT role=receiver first=0 last=0 "
              "settled=false state=described:36:list:0")
    conn.stream.sendall(frame(
        0, transfer_body(PEER_SENDER_HANDLE, 0, b"\x00\x00\x00\x00", False),
        data_message(MSG_BAR1)))
    conn.note(f"INBOUND 0 00000000 {MSG_BAR1.hex()}")
    if wait_stdin() != "SETTLE":
        conn.note("ERROR expected SETTLE")
        return
    conn.stream.sendall(frame(0, disposition_body_items([
        enc_bool(True), enc_uint(0), enc_uint(0), enc_bool(True)])))
    conn.note("DISPOSITION_SENT role=receiver first=0 last=0 "
              "settled=true state=-")
    conn.stream.sendall(frame(
        0, transfer_body(PEER_SENDER_HANDLE, 1, b"\x00\x00\x00\x01", False),
        data_message(MSG_BAR2)))
    conn.note(f"INBOUND 1 00000001 {MSG_BAR2.hex()}")
    drain_silent(conn)


def mode_amqp_window_reopen(conn):
    head = exchange_header(conn)
    conn.stream.sendall(AMQP_HEADER)
    conn.read_frame()
    conn.stream.sendall(frame(0, open_body("amqp-leanin-peer")))
    conn.read_frame()
    conn.stream.sendall(frame(0, begin_body(
        0, PEER_SESSION_INCOMING_WINDOW, PEER_SESSION_OUTGOING_WINDOW)))
    for _ in range(2):
        conn.read_frame()
    conn.stream.sendall(frame(0, attach_body(
        "receive", PEER_SENDER_HANDLE, False, SENDER_INITIAL_DELIVERY_COUNT)))
    conn.stream.sendall(frame(0, attach_body(
        "send", PEER_RECEIVER_HANDLE, True)))
    conn.stream.sendall(frame(0, flow_body(
        0, 0, 0, PEER_SESSION_OUTGOING_WINDOW,
        PEER_RECEIVER_HANDLE, 0, 8)))
    conn.stream.sendall(frame(
        0, transfer_body(PEER_SENDER_HANDLE, 0, b"\x00\x00\x00\x00", False),
        data_message(MSG_BAR1)))
    conn.note(f"INBOUND 0 00000000 {MSG_BAR1.hex()}")
    if wait_stdin() != "REOPEN":
        conn.note("ERROR expected REOPEN")
        return
    session_items = [enc_uint(1), enc_uint(64), enc_uint(0), enc_uint(64)]
    conn.stream.sendall(frame(0, flow_body_items(session_items)))
    conn.stream.sendall(frame(
        0, transfer_body(PEER_SENDER_HANDLE, 1, b"\x00\x00\x00\x01", False),
        data_message(MSG_BAR2)))
    conn.note(f"INBOUND 1 00000001 {MSG_BAR2.hex()}")
    transfer = None
    while transfer is None:
        fr = conn.read_frame()
        if fr is None:
            conn.note("TEARDOWN eof")
            return
        if fr["name"] == "transfer":
            transfer = fr
        elif fr["name"] == "disposition" or fr["name"] == "flow":
            pass
        elif fr["name"] in ("detach", "end", "close"):
            conn.events.append(fr["name"])
    if report_transfer(conn, transfer) is None:
        return
    while True:
        fr = conn.read_frame()
        if fr is None:
            break
        if fr["name"] == "transfer":
            report_transfer(conn, fr)
        elif fr["name"] in ("detach", "end", "close"):
            conn.events.append(fr["name"])
            if fr["name"] == "close":
                break
    conn.note(f"TRANSFER_COUNT {len(conn.transfers)}")
    conn.note("TEARDOWN eof")


def mode_amqp_drain(conn):
    receiver_handle = amqp_handshake(conn, record=False)
    flow = read_until_flow(conn, receiver_handle)
    if flow is None:
        return
    conn.note(f"INITIAL_FLOW {flow_fields_text(flow['fields'])} "
              f"octets={conn.octets}")
    transfer = read_until_name(conn, "transfer")
    if transfer is None:
        return
    if report_transfer(conn, transfer) is None:
        return
    drain = read_until_flow(conn, receiver_handle)
    if drain is None:
        return
    conn.drain_flows += 1
    conn.flows.append(drain["fields"])
    conn.note(f"DRAIN_FLOW {flow_fields_text(drain['fields'])} "
              f"octets={conn.octets} drain_flows={conn.drain_flows}")
    while True:
        line = stdin_line()
        if line is None:
            return
        if line == "CHECK":
            drain_available(conn, CHECK_SETTLE)
            conn.note(f"CHECK octets={conn.octets} "
                      f"dispositions={len(conn.dispositions)} "
                      f"transfers={len(conn.transfers)} "
                      f"drain_flows={conn.drain_flows}")
        elif line == "RELEASE":
            break
        else:
            conn.note(f"ERROR unknown control {line}")
            return
    send_peer_transfer(conn, PEER_SENDER_HANDLE, 0, b"\x00\x00\x00\x00", MSG_D)
    while True:
        fr = conn.read_frame()
        if fr is None:
            break
        if fr["name"] == "disposition":
            report_disposition(conn, fr)
            break
        if fr["name"] == "transfer":
            report_transfer(conn, fr)
        elif fr["name"] in ("detach", "end", "close"):
            handle_frame(conn, fr)
    conn.note(f"SUMMARY transfers={len(conn.transfers)} "
              f"drain_flows={conn.drain_flows} "
              f"dispositions={len(conn.dispositions)} octets={conn.octets}")
    read_until_eof(conn)


def mode_amqp_withhold_handshake(conn):
    head = conn.recv_exact(8)
    if head is None:
        conn.note("ERROR header absent")
        return
    conn.note(f"HEADER_RECEIVED {head.hex()}")
    extra = 0
    amqp_open = 0
    stdin_fd = sys.stdin.fileno()
    while True:
        try:
            ready, _, _ = select.select([conn.stream, stdin_fd], [], [],
                                        SOCKET_TIMEOUT)
        except (OSError, ValueError):
            conn.note("TEARDOWN closed")
            return
        if not ready:
            conn.note("TEARDOWN timeout")
            return
        if stdin_fd in ready:
            line = stdin_line()
            if line == "RELEASE":
                conn.note("RELEASED")
                continue
            if line is None:
                return
        if conn.stream in ready:
            try:
                chunk = conn.stream.recv(4096)
            except ssl.SSLEOFError:
                conn.note(f"TEARDOWN eof extra_octets={extra} "
                          f"amqp_open={amqp_open}")
                return
            except OSError:
                conn.note(f"TEARDOWN closed extra_octets={extra} "
                          f"amqp_open={amqp_open}")
                return
            if not chunk:
                conn.note(f"TEARDOWN eof extra_octets={extra} "
                          f"amqp_open={amqp_open}")
                return
            extra += len(chunk)
            amqp_open = 1


SINGLE_STREAM_MODES = {
    "amqp-exchange": mode_amqp_exchange,
    "amqp-hold-command": mode_amqp_hold_command,
    "amqp-hold-drain": mode_amqp_hold_drain,
    "amqp-concurrent": mode_amqp_concurrent,
    "amqp-gated-flush": mode_amqp_gated_flush,
    "amqp-close-inflight": mode_amqp_close_inflight,
    "amqp-close-disposition-control": mode_amqp_close_disposition_control,
    "amqp-deferred": mode_amqp_deferred,
    "sasl-amqp-ok": sasl_amqp_ok,
    "sasl-amqp-reject": sasl_amqp_reject,
    "amqp-no-sasl": amqp_no_sasl,
    "amqp-fatal-handle": mode_amqp_fatal_handle,
    "amqp-outcome-settlement": mode_amqp_outcome_settlement,
    "amqp-window-reopen": mode_amqp_window_reopen,
    "amqp-drain": mode_amqp_drain,
    "amqp-withhold-handshake": mode_amqp_withhold_handshake,
}

LISTENER_MODES = {
    "amqp-threshold": mode_amqp_threshold,
    "amqp-epoch-pair": mode_amqp_epoch_pair,
    "amqp-flow-matrix": mode_amqp_flow_matrix,
    "amqp-begin-matrix": mode_amqp_begin_matrix,
    "amqp-disposition-matrix": mode_amqp_disposition_matrix,
}


def run(mode):
    ctx = server_context()
    srv, port = listen_v4()
    note(f"READY {port}")
    try:
        if mode in LISTENER_MODES:
            LISTENER_MODES[mode](srv, ctx)
            return 0
        if mode not in SINGLE_STREAM_MODES:
            note("ERROR unknown mode")
            return 2
        report_connection = mode in ("sasl-amqp-ok", "sasl-amqp-reject")
        conn = accept_tls(srv, ctx, report_connection=report_connection)
        if conn is None:
            return 0
        try:
            SINGLE_STREAM_MODES[mode](conn)
        except (ssl.SSLEOFError, OSError, ValueError, IndexError) as exc:
            conn.note(f"ERROR {type(exc).__name__}: {exc}")
        finally:
            conn.close()
        return 0
    finally:
        srv.close()


def main(argv):
    if len(argv) == 2:
        return run(argv[1])
    note("ERROR bad arguments")
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
