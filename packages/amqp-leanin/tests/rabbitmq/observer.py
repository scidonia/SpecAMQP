#!/usr/bin/env python3
"""Independent observer for the RabbitMQ live smoke.

This helper is independent of the Lean smoke driver. It uses only the Python
standard library and has three modes:

  state          Read the RabbitMQ management HTTP API for queue state and the
                 decoy vhost isolation, polling with a bounded timeout.
  dlq            Open a raw AMQP 1.0 TLS connection, receive the dead-letter
                 queue message, verify its body, properties, death annotations
                 and the absence of the supplied reject condition/description,
                 then accept it.
  settle-second  Open a raw AMQP 1.0 TLS connection and attach a receiver with
                 rcv-settle-mode=second, observing RabbitMQ's detach refusal
                 with amqp:not-implemented naming the second settle mode.

The management HTTP credential and the AMQP PLAIN credential are read from
the environment only and are never printed. Output is structured lines on
stdout. Exit status 0 means the observation held, 1 means an assertion failed,
and 2 means a setup failure.
"""

import argparse
import base64
import json
import os
import socket
import ssl
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

AMQP_HEADER = b"AMQP\x00\x01\x00\x00"
SASL_HEADER = b"AMQP\x03\x01\x00\x00"

OPEN = 0x10
BEGIN = 0x11
ATTACH = 0x12
FLOW = 0x13
TRANSFER = 0x14
DISPOSITION = 0x15
DETACH = 0x16
END = 0x17
CLOSE = 0x18

SASL_MECHANISMS = 0x40
SASL_INIT = 0x41
SASL_CHALLENGE = 0x42
SASL_RESPONSE = 0x43
SASL_OUTCOME = 0x44

SOURCE = 0x28
TARGET = 0x29
ERROR_COMPOSITE = 0x1D

HEADER_DESCRIPTOR = 112
DELIVERY_ANNOTATIONS_DESCRIPTOR = 113
MESSAGE_ANNOTATIONS_DESCRIPTOR = 114
PROPERTIES_DESCRIPTOR = 115
APPLICATION_PROPERTIES_DESCRIPTOR = 116
DATA_DESCRIPTOR = 117

ACCEPTED_OUTCOME_CODE = 36
REJECTED_OUTCOME_CODE = 37
RELEASED_OUTCOME_CODE = 38

SOCKET_TIMEOUT = 15.0
STATE_POLL_TIMEOUT = 20.0


class AssertionFailure(Exception):
    pass


class SetupFailure(Exception):
    pass


def note(line):
    print(line, flush=True)


def fail_assert(message):
    raise AssertionFailure(message)


def fail_setup(message):
    raise SetupFailure(message)


def require(condition, message):
    if not condition:
        fail_assert(message)


def require_setup(condition, message):
    if not condition:
        fail_setup(message)


# --- Minimal AMQP 1.0 value codec -----------------------------------------
#
# Decoded values are tuples whose first element is the value's kind:
# ("null",), ("bool", b), ("uint", n), ("ulong", n), ("ubyte", n),
# ("ushort", n), ("byte", n), ("short", n), ("int", n), ("long", n),
# ("timestamp", n), ("bin", bytes), ("str", s), ("sym", s), ("uuid", bytes),
# ("list", [v...]), ("map", [(k, v)...]), ("array", constructor, [v...]),
# ("described", descriptor, body).


def enc_null():
    return b"\x40"


def enc_bool(bit):
    return b"\x41" if bit else b"\x42"


def enc_ubyte(n):
    return b"\x50" + bytes([n])


def enc_uint(n):
    if n == 0:
        return b"\x43"
    if n < 256:
        return b"\x52" + bytes([n])
    return b"\x70" + n.to_bytes(4, "big")


def enc_ulong(n):
    if n == 0:
        return b"\x44"
    if n < 256:
        return b"\x53" + bytes([n])
    return b"\x80" + n.to_bytes(8, "big")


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
    if code < 256:
        return b"\x00\x53" + bytes([code]) + value
    return b"\x00\x80" + code.to_bytes(8, "big") + value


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
        return ("ubyte", _need(data, off, 1)), off + 1
    if code == 0x60:
        return ("ushort", _need(data, off, 2)), off + 2
    if code == 0x43:
        return ("uint", 0), off
    if code == 0x52:
        return ("uint", _need(data, off, 1)), off + 1
    if code == 0x70:
        return ("uint", _need(data, off, 4)), off + 4
    if code == 0x44:
        return ("ulong", 0), off
    if code == 0x53:
        return ("ulong", _need(data, off, 1)), off + 1
    if code == 0x80:
        return ("ulong", _need(data, off, 8)), off + 8
    if code == 0x51:
        return ("byte", int.from_bytes(data[off:off + 1], "big", signed=True)), off + 1
    if code == 0x61:
        return ("short", int.from_bytes(data[off:off + 2], "big", signed=True)), off + 2
    if code == 0x54:
        return ("int", int.from_bytes(data[off:off + 1], "big", signed=True)), off + 1
    if code == 0x71:
        return ("int", int.from_bytes(data[off:off + 4], "big", signed=True)), off + 4
    if code == 0x55:
        return ("long", int.from_bytes(data[off:off + 1], "big", signed=True)), off + 1
    if code == 0x81:
        return ("long", int.from_bytes(data[off:off + 8], "big", signed=True)), off + 8
    if code == 0x83:
        return ("timestamp", int.from_bytes(data[off:off + 8], "big", signed=True)), off + 8
    if code == 0x98:
        return ("uuid", bytes(data[off:off + 16])), off + 16
    if code == 0x72:
        return ("float", bytes(data[off:off + 4])), off + 4
    if code == 0x82:
        return ("double", bytes(data[off:off + 8])), off + 8
    if code == 0x73:
        return ("char", int.from_bytes(data[off:off + 4], "big")), off + 4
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
        items = []
        for _ in range(count):
            item, pos = read_value(data, pos)
            items.append(item)
        if count % 2 != 0:
            raise ValueError("map8 declares an odd item count")
        if pos != end:
            raise ValueError("map8 size disagrees with its items")
        pairs = [(items[i], items[i + 1]) for i in range(0, len(items), 2)]
        return ("map", pairs), end
    if code == 0xd1:
        size = _need(data, off, 4)
        count = _need(data, off + 4, 4)
        end = off + 4 + size
        pos = off + 8
        items = []
        for _ in range(count):
            item, pos = read_value(data, pos)
            items.append(item)
        if count % 2 != 0:
            raise ValueError("map32 declares an odd item count")
        if pos != end:
            raise ValueError("map32 size disagrees with its items")
        pairs = [(items[i], items[i + 1]) for i in range(0, len(items), 2)]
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


def as_int(value):
    if value and value[0] in ("uint", "ulong", "ubyte", "ushort", "int", "long", "byte", "short"):
        return value[1]
    return None


def field(items, index):
    if items and 0 < index <= len(items):
        return items[index - 1]
    return None


def map_lookup(value, name):
    if not value or value[0] != "map":
        return None
    candidates = (("sym", name), ("str", name))
    for key, val in value[1]:
        if key in candidates:
            return val
    return None


def text_equal(value, text):
    return value is not None and value[0] in ("str", "sym") and value[1] == text


def parse_sections(payload):
    sections = []
    off = 0
    while off < len(payload):
        value, off = read_value(payload, off)
        if value[0] != "described":
            raise ValueError("message section is not a described value")
        sections.append(value)
    return sections


def sections_by_code(sections, code):
    return [value for value in sections if as_int(value[1]) == code]


def value_mentions(value, needle):
    kind = value[0]
    if kind in ("str", "sym"):
        return value[1] == needle
    if kind == "bin":
        return needle.encode("utf-8") in value[1]
    if kind == "list":
        return any(value_mentions(item, needle) for item in value[1])
    if kind == "map":
        return any(value_mentions(key, needle) or value_mentions(val, needle)
                   for key, val in value[1])
    if kind == "array":
        return any(value_mentions(item, needle) for item in value[2])
    if kind == "described":
        return value_mentions(value[1], needle) or value_mentions(value[2], needle)
    return False


# --- Frames and TLS connection --------------------------------------------


def frame(channel, body, payload=b"", frame_type=0):
    content = body + payload
    return ((8 + len(content)).to_bytes(4, "big")
            + bytes([2, frame_type]) + channel.to_bytes(2, "big") + content)


def sasl_frame(body):
    return frame(0, body, b"", 1)


class RawAmqp:
    def __init__(self, stream):
        self.stream = stream
        self.stream.settimeout(SOCKET_TIMEOUT)

    def recv_exact(self, count):
        data = b""
        while len(data) < count:
            chunk = self.stream.recv(count - len(data))
            if not chunk:
                return None
            data += chunk
        return data

    def send(self, data):
        self.stream.sendall(data)

    def expect_protocol_header(self):
        head = self.recv_exact(8)
        if head != AMQP_HEADER:
            fail_setup("broker did not send the AMQP 1.0 protocol header after SASL")

    def read_frame(self):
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
        value, used = read_value(content, 0)
        if value[0] != "described":
            raise ValueError("frame body is not a described performative")
        fields = value[2][1] if value[2][0] == "list" else []
        return {
            "channel": channel,
            "type": frame_type,
            "code": as_int(value[1]),
            "fields": fields,
            "payload": content[used:],
        }


def tls_connect(port, ca_file):
    try:
        raw = socket.create_connection(("127.0.0.1", port), timeout=SOCKET_TIMEOUT)
        raw.settimeout(SOCKET_TIMEOUT)
        context = ssl.create_default_context(cafile=ca_file)
        context.check_hostname = True
        context.verify_mode = ssl.CERT_REQUIRED
        stream = context.wrap_socket(raw, server_hostname="localhost")
        stream.settimeout(SOCKET_TIMEOUT)
        return RawAmqp(stream)
    except Exception as exc:
        fail_setup(f"TLS connection failed: {type(exc).__name__}")


def credentials_from_env():
    user = os.environ.get("RABBITMQ_SMOKE_USER", "smoke-user")
    password = os.environ.get("RABBITMQ_SMOKE_PASSWORD")
    if not password:
        fail_setup("RABBITMQ_SMOKE_PASSWORD is unset")
    return user, password


def wait_frame(conn, wanted, what):
    while True:
        fr = conn.read_frame()
        if fr is None:
            fail_setup(f"connection closed before {what}")
        if fr["code"] == wanted:
            return fr
        if fr["code"] == CLOSE:
            fail_setup(f"broker closed the connection before {what}")
        if fr["code"] == DETACH:
            fail_assert(f"broker detached before {what}")
        if fr["code"] in (SASL_CHALLENGE, SASL_RESPONSE):
            fail_setup(f"unexpected SASL frame while waiting for {what}")


def sasl_and_open(conn, user, password, vhost):
    conn.send(SASL_HEADER)
    sasl_head = conn.recv_exact(8)
    if sasl_head != SASL_HEADER:
        fail_setup("broker did not send the SASL 1.0 protocol header")
    mechanisms = wait_frame(conn, SASL_MECHANISMS, "sasl-mechanisms")
    offered = field(mechanisms["fields"], 1)
    names = []
    if offered and offered[0] == "array":
        names = [item[1] if len(item) > 1 else None for item in offered[2]]
    elif offered and offered[0] == "list":
        names = [item[1] if item and len(item) > 1 else None for item in offered[1]]
    require_setup("PLAIN" in names, "broker did not offer SASL PLAIN")
    response = b"\x00" + user.encode("utf-8") + b"\x00" + password.encode("utf-8")
    conn.send(sasl_frame(enc_described(
        SASL_INIT, enc_list([enc_sym("PLAIN"), enc_bin(response), enc_null()]))))
    outcome = wait_frame(conn, SASL_OUTCOME, "sasl-outcome")
    code = field(outcome["fields"], 1)
    require_setup(as_int(code) == 0, "SASL PLAIN was refused")
    conn.send(AMQP_HEADER)
    conn.expect_protocol_header()
    conn.send(frame(0, enc_described(OPEN, enc_list([
        enc_str("rabbitmq-smoke-observer"), enc_str("vhost:" + vhost)]))))
    wait_frame(conn, OPEN, "open")
    conn.send(frame(0, enc_described(BEGIN, enc_list([
        enc_null(), enc_uint(0), enc_uint(64), enc_uint(64)]))))
    wait_frame(conn, BEGIN, "begin")


def attach_receiver_body(name, handle, rcv_settle_mode, source_address):
    items = [
        enc_str(name),
        enc_uint(handle),
        enc_bool(True),
        enc_null(),
        enc_ubyte(rcv_settle_mode),
        enc_described(SOURCE, enc_list([enc_str(source_address)])),
    ]
    return enc_described(ATTACH, enc_list(items))


def send_flow(conn, handle, delivery_count, link_credit):
    conn.send(frame(0, enc_described(FLOW, enc_list([
        enc_uint(0), enc_uint(64), enc_uint(0), enc_uint(64),
        enc_uint(handle), enc_uint(delivery_count), enc_uint(link_credit)]))))


def send_disposition_accepted(conn, delivery_id):
    state = enc_described(ACCEPTED_OUTCOME_CODE, enc_list([]))
    conn.send(frame(0, enc_described(DISPOSITION, enc_list([
        enc_bool(True), enc_uint(delivery_id), enc_uint(delivery_id),
        enc_bool(True), state]))))


def graceful_close(conn):
    try:
        conn.send(frame(0, enc_described(DETACH, enc_list([
            enc_uint(0), enc_bool(True)]))))
        conn.send(frame(0, enc_described(END, enc_list([]))))
        conn.send(frame(0, enc_described(CLOSE, enc_list([]))))
        deadline = time.monotonic() + 3.0
        while time.monotonic() < deadline:
            conn.stream.settimeout(max(0.05, deadline - time.monotonic()))
            fr = conn.read_frame()
            if fr is None or fr["code"] == CLOSE:
                break
    except Exception:
        pass
    try:
        conn.stream.close()
    except OSError:
        pass


def wait_transfer(conn, what):
    payload = b""
    delivery_id = None
    settled = False
    while True:
        fr = conn.read_frame()
        if fr is None:
            fail_setup(f"connection closed while waiting for {what}")
        code = fr["code"]
        if code == TRANSFER:
            fields = fr["fields"]
            if delivery_id is None:
                delivery_id = as_int(field(fields, 2))
            more = field(fields, 6)
            if settled is False and field(fields, 5) is not None:
                settled_value = field(fields, 5)
                settled = bool(settled_value and settled_value[0] == "bool"
                               and settled_value[1])
            payload += fr["payload"]
            if not (more and more[0] == "bool" and more[1]):
                return delivery_id, settled, payload
        elif code == DETACH:
            fail_assert(f"broker detached while waiting for {what}")
        elif code == CLOSE:
            fail_assert(f"broker closed the connection while waiting for {what}")
        elif code in (ATTACH, FLOW, DISPOSITION, END):
            continue
        elif fr["type"] == 1:
            continue


# --- Fixed message expectations -------------------------------------------

SMOKE_PAYLOAD = bytes(((i * 17) + 5) & 0xFF for i in range(29))
SMOKE_MESSAGE_ID = 4242
SMOKE_CORRELATION_ID = bytes([0xCA, 0xFE, 0xBA, 0xBE])
SMOKE_CONTENT_TYPE = "application/smoke"
SMOKE_CONTENT_ENCODING = "identity"
SMOKE_CREATION_TIME = 1700000000000
SMOKE_GROUP_ID = "smoke-group"
SMOKE_REPLY_TO_GROUP_ID = "smoke-reply-group"
SMOKE_APP_PROPERTIES = {
    "text": ("str", "value"),
    "uint": ("uint", 7),
    "ulong": ("ulong", 9),
    "flag": ("bool", True),
    "bytes": ("bin", bytes([2, 4, 6])),
}
SMOKE_MARKER = ("str", "synthetic-marker")


def check_properties(sections, label):
    props = sections_by_code(sections, PROPERTIES_DESCRIPTOR)
    require(len(props) == 1, f"{label} has {len(props)} properties sections, expected 1")
    items = props[0][2][1]
    require(field(items, 1) == ("ulong", SMOKE_MESSAGE_ID),
            f"{label} message-id is {field(items, 1)!r}, expected ulong {SMOKE_MESSAGE_ID}")
    require(field(items, 6) == ("bin", SMOKE_CORRELATION_ID),
            f"{label} correlation-id is {field(items, 6)!r}, expected binary")
    require(field(items, 7) == ("sym", SMOKE_CONTENT_TYPE),
            f"{label} content-type is {field(items, 7)!r}, expected symbol {SMOKE_CONTENT_TYPE}")
    require(field(items, 8) == ("sym", SMOKE_CONTENT_ENCODING),
            f"{label} content-encoding is {field(items, 8)!r}, expected symbol {SMOKE_CONTENT_ENCODING}")
    require(field(items, 10) == ("timestamp", SMOKE_CREATION_TIME),
            f"{label} creation-time is {field(items, 10)!r}")
    require(field(items, 11) == ("str", SMOKE_GROUP_ID),
            f"{label} group-id is {field(items, 11)!r}")
    require(field(items, 13) == ("str", SMOKE_REPLY_TO_GROUP_ID),
            f"{label} reply-to-group-id is {field(items, 13)!r}")


def check_application_properties(sections, label):
    apps = sections_by_code(sections, APPLICATION_PROPERTIES_DESCRIPTOR)
    require(len(apps) == 1, f"{label} has {len(apps)} application-properties sections, expected 1")
    pairs = apps[0][2][1]
    for key, expected in SMOKE_APP_PROPERTIES.items():
        found = None
        for pair_key, pair_value in pairs:
            if text_equal(pair_key, key):
                found = pair_value
                break
        require(found == expected,
                f"{label} application property {key} is {found!r}, expected {expected!r}")


def check_data(sections, label):
    datas = sections_by_code(sections, DATA_DESCRIPTOR)
    require(len(datas) >= 1, f"{label} has no data section")
    body = b"".join(value[2][1] for value in datas if value[2][0] == "bin")
    require(body == SMOKE_PAYLOAD,
            f"{label} data body is {len(body)} bytes, differs from fixed payload")


def check_annotations(sections, queue, label):
    annotations = sections_by_code(sections, MESSAGE_ANNOTATIONS_DESCRIPTOR)
    require(len(annotations) == 1,
            f"{label} has {len(annotations)} message-annotations sections, expected 1")
    annotation_map = annotations[0][2]
    marker = map_lookup(annotation_map, "x-smoke-marker")
    require(marker == SMOKE_MARKER,
            f"{label} marker annotation is {marker!r}, expected {SMOKE_MARKER!r}")
    reason = map_lookup(annotation_map, "x-last-death-reason")
    require(text_equal(reason, "rejected"),
            f"{label} x-last-death-reason is {reason!r}, expected rejected")
    queue_annotation = map_lookup(annotation_map, "x-last-death-queue")
    require(text_equal(queue_annotation, queue),
            f"{label} x-last-death-queue is {queue_annotation!r}, expected {queue}")
    deaths = map_lookup(annotation_map, "x-opt-deaths")
    require(deaths is not None and deaths[0] == "array",
            f"{label} x-opt-deaths is {deaths!r}, expected an array")
    rejected = False
    for entry in deaths[2]:
        entry_reason = map_lookup(entry, "reason")
        entry_queue = map_lookup(entry, "queue")
        if (text_equal(entry_reason, "rejected")
                and (text_equal(entry_queue, queue))):
            rejected = True
    require(rejected,
            f"{label} x-opt-deaths has no entry with reason rejected for queue {queue}")


def mode_state(args):
    password = os.environ.get("RABBITMQ_SMOKE_PASSWORD")
    require_setup(bool(password), "RABBITMQ_SMOKE_PASSWORD is unset")
    user = os.environ.get("RABBITMQ_SMOKE_USER", "smoke-user")
    token = base64.b64encode(f"{user}:{password}".encode("utf-8")).decode("ascii")
    base = f"http://127.0.0.1:{args.mgmt_port}"

    def queue_state(vhost, queue):
        url = f"{base}/api/queues/{urllib.parse.quote(vhost, safe='')}/{urllib.parse.quote(queue, safe='')}"
        request = urllib.request.Request(url, headers={"Authorization": f"Basic {token}"})
        try:
            with urllib.request.urlopen(request, timeout=5) as response:
                return json.loads(response.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            fail_setup(f"management API returned HTTP {exc.code} for queue {queue}")
        except Exception as exc:
            fail_setup(f"management API request failed: {type(exc).__name__}")

    checks = [
        ("scratch", args.vhost, args.queue),
        ("decoy", args.decoy_vhost, args.decoy_queue),
    ]
    if args.dlq:
        checks.append(("dlq", args.vhost, args.dlq))
    deadline = time.monotonic() + STATE_POLL_TIMEOUT
    while True:
        results = []
        all_empty = True
        for role, vhost, queue in checks:
            state = queue_state(vhost, queue)
            messages = int(state.get("messages", 0))
            ready = int(state.get("messages_ready", 0))
            unacked = int(state.get("messages_unacknowledged", 0))
            results.append((role, vhost, queue, messages, ready, unacked))
            if messages != 0 or ready != 0 or unacked != 0:
                all_empty = False
        if all_empty:
            for role, vhost, queue, messages, ready, unacked in results:
                note(f"OBSERVER {args.label} state role={role} vhost={vhost} queue={queue} "
                     f"messages={messages} ready={ready} unacknowledged={unacked}")
            note(f"OBSERVER {args.label} state queues-empty=true")
            return 0
        if time.monotonic() >= deadline:
            detail = "; ".join(
                f"{role}:{vhost}/{queue} messages={messages} ready={ready} unacked={unacked}"
                for role, vhost, queue, messages, ready, unacked in results)
            fail_assert(f"queue state did not settle to empty ({detail})")
        time.sleep(0.2)


def mode_dlq(args):
    user, password = credentials_from_env()
    conn = tls_connect(args.tls_port, args.ca)
    try:
        sasl_and_open(conn, user, password, args.vhost)
        conn.send(frame(0, attach_receiver_body(
            "observer-dlq", 0, 0, "/queues/" + args.dlq)))
        wait_frame(conn, ATTACH, "attach echo")
        send_flow(conn, 0, 0, 1)
        delivery_id, settled, payload = wait_transfer(conn, "DLQ transfer")
        try:
            sections = parse_sections(payload)
        except ValueError as exc:
            fail_assert(f"DLQ message did not parse: {exc}")
        check_data(sections, "OBSERVER DLQ")
        check_properties(sections, "OBSERVER DLQ")
        check_application_properties(sections, "OBSERVER DLQ")
        check_annotations(sections, args.queue, "OBSERVER DLQ")
        for section in sections:
            require(not value_mentions(section, args.condition),
                    "DLQ message carries the supplied reject condition")
            require(not value_mentions(section, args.description),
                    "DLQ message carries the supplied reject description")
        note(f"OBSERVER {args.label} dlq body-bytes={len(SMOKE_PAYLOAD)} preserved=true")
        note(f"OBSERVER {args.label} dlq properties preserved=true "
             f"content-type=symbol:{SMOKE_CONTENT_TYPE} content-encoding=symbol:{SMOKE_CONTENT_ENCODING}")
        note(f"OBSERVER {args.label} dlq application-properties preserved=true")
        note(f"OBSERVER {args.label} dlq x-last-death-reason=rejected x-opt-deaths-reason=rejected")
        note(f"OBSERVER {args.label} dlq reject-condition-present=false reject-description-present=false")
        if not settled and delivery_id is not None:
            send_disposition_accepted(conn, delivery_id)
            note(f"OBSERVER {args.label} dlq accepted=true")
        else:
            note(f"OBSERVER {args.label} dlq transfer-settled=true")
        graceful_close(conn)
        return 0
    finally:
        try:
            conn.stream.close()
        except OSError:
            pass


def mode_settle_second(args):
    user, password = credentials_from_env()
    conn = tls_connect(args.tls_port, args.ca)
    try:
        sasl_and_open(conn, user, password, args.vhost)
        conn.send(frame(0, attach_receiver_body(
            "observer-settle-second", 0, 1, "/queues/" + args.queue)))
        while True:
            fr = conn.read_frame()
            if fr is None:
                fail_assert("connection closed before the settle-mode-second refusal")
            if fr["code"] == DETACH:
                error = field(fr["fields"], 3)
                require(error is not None and error[0] == "described",
                        f"detach has no error composite: {error!r}")
                require(as_int(error[1]) == ERROR_COMPOSITE,
                        f"detach error has descriptor {error[1]!r}, expected error composite")
                error_fields = error[2][1] if error[2][0] == "list" else []
                condition = field(error_fields, 1)
                description = field(error_fields, 2)
                require(text_equal(condition, "amqp:not-implemented"),
                        f"detach error condition is {condition!r}, expected amqp:not-implemented")
                description_text = description[1] if (description and description[0] in ("str", "sym")) else ""
                lowered = description_text.lower()
                require("second" in lowered,
                        f"detach error description does not name second settle mode: {description!r}")
                note(f"OBSERVER {args.label} settle-second refusal=true "
                     f"condition=amqp:not-implemented description=\"{description_text}\"")
                graceful_close(conn)
                return 0
            if fr["code"] == ATTACH or fr["code"] == FLOW:
                continue
            if fr["code"] == CLOSE:
                fail_assert("broker closed the connection instead of detaching with amqp:not-implemented")
            if fr["code"] == END:
                fail_assert("broker ended the session instead of detaching with amqp:not-implemented")
    finally:
        try:
            conn.stream.close()
        except OSError:
            pass


def build_parser():
    parser = argparse.ArgumentParser(description="Independent RabbitMQ live-smoke observer")
    sub = parser.add_subparsers(dest="mode", required=True)

    state = sub.add_parser("state")
    state.add_argument("--mgmt-port", type=int, required=True)
    state.add_argument("--vhost", required=True)
    state.add_argument("--queue", required=True)
    state.add_argument("--decoy-vhost", default="/")
    state.add_argument("--decoy-queue", required=True)
    state.add_argument("--dlq", default=None)
    state.add_argument("--label", default="RMQ")

    dlq = sub.add_parser("dlq")
    dlq.add_argument("--tls-port", type=int, required=True)
    dlq.add_argument("--ca", required=True)
    dlq.add_argument("--vhost", required=True)
    dlq.add_argument("--dlq", required=True)
    dlq.add_argument("--queue", required=True)
    dlq.add_argument("--condition", required=True)
    dlq.add_argument("--description", required=True)
    dlq.add_argument("--label", default="RMQ6")

    second = sub.add_parser("settle-second")
    second.add_argument("--tls-port", type=int, required=True)
    second.add_argument("--ca", required=True)
    second.add_argument("--vhost", required=True)
    second.add_argument("--queue", required=True)
    second.add_argument("--label", default="RMQ7")
    return parser


def main(argv):
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        if args.mode == "state":
            return mode_state(args)
        if args.mode == "dlq":
            return mode_dlq(args)
        if args.mode == "settle-second":
            return mode_settle_second(args)
        fail_setup(f"unknown mode {args.mode}")
    except AssertionFailure as exc:
        print(f"ASSERT: {exc}", file=sys.stderr)
        return 1
    except SetupFailure as exc:
        print(f"SETUP: {exc}", file=sys.stderr)
        return 2
    except Exception as exc:
        print(f"SETUP: unexpected observer failure: {type(exc).__name__}: {exc}", file=sys.stderr)
        return 2
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
