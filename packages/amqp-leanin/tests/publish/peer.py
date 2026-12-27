#!/usr/bin/env python3
"""Independent loopback peer for the AmqpLeanIn publish contracts PUB2-PUB4.

The peer binds a TLS listener on 127.0.0.1 with an OS-assigned ephemeral port,
prints `READY <port>`, completes the SASL Service Bus-profile PLAIN exchange
and the AMQP sender-only dialogue with each accepted connection, parses the
caller's actual frames and outbound message sections, and reports what it
observed as one flushed line per event. It makes no assertions; socket
timeouts only bound setup and liveness.

The AMQP value and frame codec is loaded read-only from ../client/peer.py with
bytecode writing disabled. The fixed PEM fixtures under ../channel/fixtures/
are read read-only.

Mode:

  pub   every connection is a sender-only Service Bus-profile client
        connection: the peer offers the Service Bus mechanism list
        MSSBCBS,PLAIN,ANONYMOUS,EXTERNAL, completes the SASL PLAIN exchange,
        exchanges OPEN and BEGIN, reports every client ATTACH it reads, sends
        its receiver ATTACH for "send" and a credit Flow (handle 20, credit 8),
        then serves frames until the client's CLOSE, sending an accepted
        disposition for each outbound transfer.

Report vocabulary (stable key=value or fixed token fields):

  READY <port>
  MECHANISMS conn=<n> list=MSSBCBS,PLAIN,ANONYMOUS,EXTERNAL
  SASL_INIT conn=<n> mechanism=<name> response=<hex|->
  AUTH_ACCEPTED conn=<n>
  AUTH_REFUSED conn=<n>
  OPEN conn=<n> container-id=<value> hostname=<value>
  ATTACH conn=<n> name=<value> handle=<int> role=<true|false> source=<value> target=<value>
  CREDIT_SENT conn=<n> handle=<int> link-credit=<int>
  CONNECT conn=<n>
  CLIENT_FLOW conn=<n> handle=<int> delivery-count=<int> link-credit=<int> drain=<true|false|->
  OUTBOUND conn=<n> id=<int> tag=<hex> format=<int> sections=<int> \
section-types=<comma-list> message-id=<value> content-type=<value> \
app=<none|key:value|...> data-count=<int> data=<hex>
  DISPOSITION_SENT conn=<n> role=receiver first=<int> last=<int> settled=true state=<marker>
  CLIENT_DISPOSITION conn=<n> role=<sender|receiver> first=<int> last=<int> settled=<true|false> state=<marker>
  FRAME conn=<n> <performative>
  CLOSED conn=<n>
  STATS attempts=<n> conns=<n> bytes=<n>    (reply to standard-input PROBE)

A `<value>` token follows the sender peer grammar: `absent`, `null`,
`bool.true`/`bool.false`, `int.<n>`, `str.<hex>`, `sym.<hex>`, `bin.<hex>`,
`list.<n>[...]`, `map.<n>{...}`, or `described.<descriptor>(<body>)`. The
application-properties `app` token is ordered `key:value` pairs joined by `|`
(`none` for an empty or absent map), with each token preserving its wire
constructor: `str.<hex>`, `sym.<hex>`, `bin.<hex>`, `ulong.<n>` (wire codes
0x44/0x53/0x80), `uint.<n>` (0x43/0x52/0x70), other integer families with
their own name (`int`, `long`, `ubyte`, `ushort`, `byte`, `short`), booleans
`bool.true`/`bool.false`, or `null`.

Standard input accepts `PROBE`, printing and flushing
`STATS attempts=<n> conns=<n> bytes=<n>`: attempts is the number of loopback
TCP connections accepted, conns is the number of completed server-side TLS
handshakes, and bytes is the total post-TLS application bytes received from
clients across all connections.
"""

import importlib.util
import pathlib
import select
import socket
import ssl
import sys
import threading

# Loading the client codec read-only must not write bytecode caches into the
# existing tests/client contract directory.
sys.dont_write_bytecode = True

_HERE = pathlib.Path(__file__).resolve().parent


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# The client peer owns the AMQP value and frame codec; it is a read-only
# contract file for its own package.
A1 = _load("publish_client_peer_codec", _HERE.parent / "client" / "peer.py")

_orig_read_with_constructor = A1.read_with_constructor


def _read_with_constructor_maps(code, data, off):
    """Read AMQP maps with the spec's item count (two items per pair)."""
    if code == 0xc1:
        size = A1._need(data, off, 1)
        count = A1._need(data, off + 1, 1)
        end = off + 1 + size
        pos = off + 2
    elif code == 0xd1:
        size = A1._need(data, off, 4)
        count = A1._need(data, off + 4, 4)
        end = off + 4 + size
        pos = off + 8
    else:
        return _orig_read_with_constructor(code, data, off)
    if count % 2 != 0:
        raise ValueError("map count is not an even number of items")
    if end > len(data):
        raise ValueError("map size runs past the buffer")
    pairs = []
    for _ in range(count // 2):
        key, pos = A1.read_value(data, pos)
        value, pos = A1.read_value(data, pos)
        pairs.append((key, value))
    if pos != end:
        raise ValueError("map size disagrees with its pairs")
    return ("map", pairs), end


A1.read_with_constructor = _read_with_constructor_maps

CERT_FILE = _HERE.parent / "channel" / "fixtures" / "trusted-leaf.pem"
KEY_FILE = _HERE.parent / "channel" / "fixtures" / "trusted-leaf-key.pem"
CA_FILE = _HERE.parent / "channel" / "fixtures" / "trusted-ca.pem"

AMQP_HEADER = A1.AMQP_HEADER
SASL_HEADER = A1.SASL_HEADER
SASL_MECHANISMS = A1.SASL_MECHANISMS
SASL_OUTCOME = A1.SASL_OUTCOME

PEER_OPEN_CONTAINER = "amqp-leanin-publish-peer"
PEER_RECEIVER_HANDLE = A1.PEER_RECEIVER_HANDLE
SESSION_INCOMING_WINDOW = A1.PEER_SESSION_INCOMING_WINDOW
SESSION_OUTGOING_WINDOW = A1.PEER_SESSION_OUTGOING_WINDOW
SENDER_CREDIT = 8

SB_MECHANISMS = ("MSSBCBS", "PLAIN", "ANONYMOUS", "EXTERNAL")

PROPERTIES_DESCRIPTOR = 0x73
APPLICATION_PROPERTIES_DESCRIPTOR = 0x74
DATA_DESCRIPTOR = 0x75

SECTION_NAMES = {
    PROPERTIES_DESCRIPTOR: "properties",
    APPLICATION_PROPERTIES_DESCRIPTOR: "application-properties",
    DATA_DESCRIPTOR: "data",
}

INT_FAMILIES = (
    "ulong", "uint", "int", "long", "ubyte", "ushort", "byte", "short",
    "smallint", "smalllong",
)

MODES = ("pub",)

_note_lock = threading.Lock()


def note(line):
    with _note_lock:
        print(line, flush=True)


def close_quietly(obj):
    if obj is None:
        return
    try:
        obj.close()
    except OSError:
        pass


def enc_sym_array(symbols):
    """Encode a `multiple symbol` field value: array8 of symbol8 elements."""
    encoded = [name.encode("utf-8") for name in symbols]
    body = b"\xa3" + b"".join(bytes([len(item)]) + item for item in encoded)
    return b"\xe0" + bytes([len(body) + 1, len(symbols)]) + body


# --- Constructor-preserving value codec for the outbound sections ---------


def read_ctor_with(code, data, off):
    if code == 0x50:
        return ("ubyte", A1._need(data, off, 1)), off + 1
    if code == 0x51:
        return ("byte", int.from_bytes(data[off:off + 1], "big", signed=True)), off + 1
    if code == 0x60:
        return ("ushort", A1._need(data, off, 2)), off + 2
    if code == 0x61:
        return ("short", int.from_bytes(data[off:off + 2], "big", signed=True)), off + 2
    if code == 0x52:
        return ("uint", A1._need(data, off, 1)), off + 1
    if code == 0x43:
        return ("uint", 0), off
    if code == 0x70:
        return ("uint", A1._need(data, off, 4)), off + 4
    if code == 0x53:
        return ("ulong", A1._need(data, off, 1)), off + 1
    if code == 0x44:
        return ("ulong", 0), off
    if code == 0x80:
        return ("ulong", A1._need(data, off, 8)), off + 8
    if code == 0x54:
        return ("smallint", int.from_bytes(data[off:off + 1], "big", signed=True)), off + 1
    if code == 0x55:
        return ("smalllong", int.from_bytes(data[off:off + 1], "big", signed=True)), off + 1
    if code == 0x71:
        return ("int", int.from_bytes(data[off:off + 4], "big", signed=True)), off + 4
    if code == 0x81:
        return ("long", int.from_bytes(data[off:off + 8], "big", signed=True)), off + 8
    if code == 0x45:
        return ("list", []), off
    if code == 0xc0:
        size = A1._need(data, off, 1)
        count = A1._need(data, off + 1, 1)
        end = off + 1 + size
        pos = off + 2
        items = []
        for _ in range(count):
            item, pos = read_ctor_value(data, pos)
            items.append(item)
        if pos != end:
            raise ValueError("list8 size disagrees with its elements")
        return ("list", items), end
    if code == 0xd0:
        size = A1._need(data, off, 4)
        count = A1._need(data, off + 4, 4)
        end = off + 4 + size
        pos = off + 8
        items = []
        for _ in range(count):
            item, pos = read_ctor_value(data, pos)
            items.append(item)
        if pos != end:
            raise ValueError("list32 size disagrees with its elements")
        return ("list", items), end
    if code == 0xc1:
        size = A1._need(data, off, 1)
        count = A1._need(data, off + 1, 1)
        end = off + 1 + size
        pos = off + 2
        if count % 2 != 0:
            raise ValueError("map count is not an even number of items")
        pairs = []
        for _ in range(count // 2):
            key, pos = read_ctor_value(data, pos)
            value, pos = read_ctor_value(data, pos)
            pairs.append((key, value))
        if pos != end:
            raise ValueError("map8 size disagrees with its pairs")
        return ("map", pairs), end
    if code == 0xd1:
        size = A1._need(data, off, 4)
        count = A1._need(data, off + 4, 4)
        end = off + 4 + size
        pos = off + 8
        if count % 2 != 0:
            raise ValueError("map count is not an even number of items")
        pairs = []
        for _ in range(count // 2):
            key, pos = read_ctor_value(data, pos)
            value, pos = read_ctor_value(data, pos)
            pairs.append((key, value))
        if pos != end:
            raise ValueError("map32 size disagrees with its pairs")
        return ("map", pairs), end
    if code == 0x00:
        descriptor, pos = read_ctor_value(data, off)
        value, pos = read_ctor_value(data, pos)
        return ("described", descriptor, value), pos
    return A1.read_with_constructor(code, data, off)


def read_ctor_value(data, off):
    if off >= len(data):
        raise ValueError("value past the end of the buffer")
    return read_ctor_with(data[off], data, off + 1)


def ctor_int_of(value):
    if value and value[0] in INT_FAMILIES:
        return value[1]
    return None


def generic_token(value):
    if value is None:
        return "absent"
    kind = value[0]
    if kind == "null":
        return "null"
    if kind == "bool":
        return "bool.true" if value[1] else "bool.false"
    if kind in INT_FAMILIES:
        return "int." + str(value[1])
    if kind == "str":
        return "str." + value[1].encode("utf-8").hex()
    if kind == "sym":
        return "sym." + value[1].encode("utf-8").hex()
    if kind == "bin":
        return "bin." + value[1].hex()
    if kind == "list":
        items = ",".join(generic_token(item) for item in value[1])
        return "list." + str(len(value[1])) + "[" + items + "]"
    if kind == "map":
        pairs = "|".join(generic_token(k) + ":" + generic_token(v)
                         for k, v in value[1])
        return "map." + str(len(value[1])) + "{" + pairs + "}"
    if kind == "described":
        return ("described." + generic_token(value[1])
                + "(" + generic_token(value[2]) + ")")
    if kind == "array":
        items = ",".join(generic_token(item) for item in value[2])
        return ("array." + str(value[1]) + "." + str(len(value[2]))
                + "[" + items + "]")
    return str(value).replace(" ", "_")


def app_token(value):
    if value is None:
        return "null"
    kind = value[0]
    if kind == "null":
        return "null"
    if kind == "bool":
        return "bool.true" if value[1] else "bool.false"
    if kind in INT_FAMILIES:
        return kind + "." + str(value[1])
    if kind == "str":
        return "str." + value[1].encode("utf-8").hex()
    if kind == "sym":
        return "sym." + value[1].encode("utf-8").hex()
    if kind == "bin":
        return "bin." + value[1].hex()
    if kind == "list":
        items = ",".join(app_token(item) for item in value[1])
        return "list." + str(len(value[1])) + "[" + items + "]"
    if kind == "map":
        pairs = "|".join(app_token(k) + ":" + app_token(v)
                         for k, v in value[1])
        return "map." + str(len(value[1])) + "{" + pairs + "}"
    if kind == "described":
        return ("described." + app_token(value[1])
                + "(" + app_token(value[2]) + ")")
    return generic_token(value)


def field_token(items, index):
    if 0 < index <= len(items):
        return generic_token(items[index - 1])
    return "absent"


def parse_outbound_body(payload):
    section_types = []
    message_id = "absent"
    content_type = "absent"
    app_parts = []
    data_count = 0
    data = b""
    data_invalid = False
    off = 0
    while off < len(payload):
        value, off = read_ctor_value(payload, off)
        if value[0] != "described":
            section_types.append("raw")
            continue
        code = ctor_int_of(value[1])
        section_types.append(SECTION_NAMES.get(code, "code:" + str(code)))
        body = value[2]
        if code == PROPERTIES_DESCRIPTOR:
            items = body[1] if body and body[0] == "list" else []
            message_id = field_token(items, 1)
            content_type = field_token(items, 7)
        elif code == APPLICATION_PROPERTIES_DESCRIPTOR:
            pairs = body[1] if body and body[0] == "map" else []
            for key, item in pairs:
                app_parts.append(app_token(key) + ":" + app_token(item))
        elif code == DATA_DESCRIPTOR:
            if body and body[0] == "bin":
                data += body[1]
                data_count += 1
            else:
                data_invalid = True
    return {
        "section_types": section_types,
        "section_types_text": (",".join(section_types)
                               if section_types else "none"),
        "message_id": message_id,
        "content_type": content_type,
        "app_text": "|".join(app_parts) if app_parts else "none",
        "data_count": data_count,
        "data_text": "invalid" if data_invalid else data.hex(),
    }


# --- Frame reporting ------------------------------------------------------


def show_int(value):
    return "-" if value is None else str(value)


def report_open(conn_no, frame):
    fields = frame["fields"]
    note("OPEN conn=" + str(conn_no)
         + " container-id=" + generic_token(A1.field(fields, 1))
         + " hostname=" + generic_token(A1.field(fields, 2)))


def report_attach(conn_no, frame):
    fields = frame["fields"]
    handle = A1.int_of(A1.field(fields, 2))
    note("ATTACH conn=" + str(conn_no)
         + " name=" + generic_token(A1.field(fields, 1))
         + " handle=" + show_int(handle)
         + " role=" + A1.bool_token(A1.field(fields, 3))
         + " source=" + generic_token(A1.field(fields, 6))
         + " target=" + generic_token(A1.field(fields, 7)))


def report_flow(conn_no, frame):
    fields = frame["fields"]
    handle = A1.int_of(A1.field(fields, 5))
    delivery_count = A1.int_of(A1.field(fields, 6))
    link_credit = A1.int_of(A1.field(fields, 7))
    drain = A1.bool_of(A1.field(fields, 9))
    drain_text = "-" if drain is None else ("true" if drain else "false")
    note("CLIENT_FLOW conn=" + str(conn_no)
         + " handle=" + show_int(handle)
         + " delivery-count=" + show_int(delivery_count)
         + " link-credit=" + show_int(link_credit)
         + " drain=" + drain_text)


def report_outbound(conn_no, frame):
    fields = frame["fields"]
    delivery_id = A1.int_of(A1.field(fields, 2))
    tag_field = A1.field(fields, 3)
    tag_hex = tag_field[1].hex() if tag_field and tag_field[0] == "bin" else "?"
    message_format = A1.int_of(A1.field(fields, 4))
    try:
        parsed = parse_outbound_body(frame["payload"])
    except ValueError as exc:
        note(f"OUTBOUND conn={conn_no} parse-fail={type(exc).__name__}")
        return None
    note("OUTBOUND conn=" + str(conn_no)
         + " id=" + show_int(delivery_id)
         + " tag=" + tag_hex
         + " format=" + show_int(message_format)
         + " sections=" + str(len(parsed["section_types"]))
         + " section-types=" + parsed["section_types_text"]
         + " message-id=" + parsed["message_id"]
         + " content-type=" + parsed["content_type"]
         + " app=" + parsed["app_text"]
         + " data-count=" + str(parsed["data_count"])
         + " data=" + parsed["data_text"])
    return {"delivery_id": delivery_id}


def send_accepted(stream, conn_no, delivery_id):
    items = [
        A1.enc_bool(True),
        A1.enc_uint(delivery_id),
        A1.enc_uint(delivery_id),
        A1.enc_bool(True),
        A1.accepted_state(),
    ]
    stream.sendall(A1.frame(0, A1.disposition_body_items(items)))
    value, _ = A1.read_value(A1.accepted_state(), 0)
    state = A1.state_marker(value)
    note(f"DISPOSITION_SENT conn={conn_no} role=receiver "
         f"first={delivery_id} last={delivery_id} settled=true state={state}")


def report_client_disposition(conn_no, frame):
    fields = frame["fields"]
    note("CLIENT_DISPOSITION conn=" + str(conn_no)
         + " role=" + A1.role_token(A1.field(fields, 1))
         + " first=" + A1.field_canonical(fields, 2)
         + " last=" + A1.field_canonical(fields, 3)
         + " settled=" + A1.bool_token(A1.field(fields, 4))
         + " state=" + A1.state_marker(A1.field(fields, 5)))


class CountedStream:
    """A TLS stream that counts post-TLS application bytes received."""

    def __init__(self, stream, peer):
        self.stream = stream
        self.peer = peer

    def recv(self, count):
        chunk = self.stream.recv(count)
        if chunk:
            with self.peer.lock:
                self.peer.bytes += len(chunk)
        return chunk

    def sendall(self, data):
        return self.stream.sendall(data)

    def settimeout(self, timeout):
        self.stream.settimeout(timeout)

    def pending(self):
        return self.stream.pending()

    def fileno(self):
        return self.stream.fileno()

    def close(self):
        close_quietly(self.stream)


class Peer:
    def __init__(self, mode):
        self.mode = mode
        self.lock = threading.Lock()
        self.next_conn = 0
        self.attempts = 0
        self.conns = 0
        self.bytes = 0
        self.context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        self.context.load_cert_chain(str(CERT_FILE), str(KEY_FILE))
        self.context.load_verify_locations(cafile=str(CA_FILE))
        self.context.minimum_version = ssl.TLSVersion.TLSv1_2
        self.listener, self.port = A1.listen_v4()

    def run(self):
        note("READY " + str(self.port))
        threading.Thread(target=self._stdin_loop, daemon=True).start()
        self._accept_loop()

    def _stdin_loop(self):
        for raw in sys.stdin:
            parts = raw.strip().split()
            if not parts:
                continue
            if parts == ["PROBE"]:
                with self.lock:
                    attempts = self.attempts
                    conns = self.conns
                    received = self.bytes
                note(f"STATS attempts={attempts} conns={conns} bytes={received}")
            else:
                note("ERROR unknown command")

    def _accept_loop(self):
        self.listener.settimeout(0.2)
        while True:
            try:
                sock, _ = self.listener.accept()
            except socket.timeout:
                continue
            except OSError:
                return
            with self.lock:
                self.attempts += 1
                self.next_conn += 1
                conn_no = self.next_conn
            threading.Thread(target=self._handle,
                             args=(sock, conn_no), daemon=True).start()

    def _handle(self, sock, conn_no):
        try:
            sock.settimeout(A1.SOCKET_TIMEOUT)
            tls = self.context.wrap_socket(
                sock, server_side=True, suppress_ragged_eofs=False)
        except Exception:
            close_quietly(sock)
            return
        with self.lock:
            self.conns += 1
        stream = CountedStream(tls, self)
        conn = A1.Conn(stream)
        try:
            if self._sasl_exchange(conn, conn_no):
                if self._handshake(conn, conn_no):
                    self._serve(conn, conn_no)
        except (ssl.SSLError, OSError, ValueError):
            pass
        finally:
            close_quietly(tls)

    def _sasl_exchange(self, conn, conn_no):
        stream = conn.stream
        head = conn.recv_exact(8)
        if head != SASL_HEADER:
            note(f"ERROR conn={conn_no} sasl-header")
            return False
        stream.sendall(SASL_HEADER)
        stream.sendall(A1.sasl_frame(A1.enc_described(
            SASL_MECHANISMS, A1.enc_list([enc_sym_array(SB_MECHANISMS)]))))
        note(f"MECHANISMS conn={conn_no} list=" + ",".join(SB_MECHANISMS))
        fr = conn.read_frame(A1.SASL_PERFORMATIVES)
        if fr is None or fr["name"] != "sasl-init":
            note(f"ERROR conn={conn_no} sasl-init")
            return False
        mechanism = A1.text_of(A1.field(fr["fields"], 1))
        response = A1.field(fr["fields"], 2)
        if response and response[0] == "bin":
            response_hex = response[1].hex()
            response_len = len(response[1])
        else:
            response_hex = "-"
            response_len = 0
        note(f"SASL_INIT conn={conn_no} mechanism={mechanism} "
             f"response={response_hex}")
        accepted = mechanism == "PLAIN" and response_len > 0
        code = 0 if accepted else 1
        stream.sendall(A1.sasl_frame(A1.enc_described(
            SASL_OUTCOME, A1.enc_list([A1.enc_ubyte(code)]))))
        note(("AUTH_ACCEPTED" if accepted else "AUTH_REFUSED")
             + f" conn={conn_no}")
        return accepted

    def _handshake(self, conn, conn_no):
        stream = conn.stream
        head = conn.recv_exact(8)
        if head != AMQP_HEADER:
            note(f"ERROR conn={conn_no} amqp-header")
            return False
        stream.sendall(AMQP_HEADER)
        opened = conn.read_frame()
        if opened is None or opened["name"] != "open":
            note(f"ERROR conn={conn_no} open")
            return False
        report_open(conn_no, opened)
        stream.sendall(A1.frame(0, A1.open_body(PEER_OPEN_CONTAINER)))
        begun = conn.read_frame()
        if begun is None or begun["name"] != "begin":
            note(f"ERROR conn={conn_no} begin")
            return False
        stream.sendall(A1.frame(0, A1.begin_body(
            0, SESSION_INCOMING_WINDOW, SESSION_OUTGOING_WINDOW)))
        attached = False
        while not attached:
            fr = conn.read_frame()
            if fr is None:
                note(f"ERROR conn={conn_no} attach")
                return False
            name = fr["name"]
            if name == "attach":
                report_attach(conn_no, fr)
                attached = True
            elif name == "flow":
                report_flow(conn_no, fr)
            else:
                note(f"FRAME conn={conn_no} {name if name else 'unknown'}")
        stream.sendall(A1.frame(0, A1.attach_body(
            "send", PEER_RECEIVER_HANDLE, True)))
        stream.sendall(A1.frame(0, A1.flow_body(
            0, SESSION_INCOMING_WINDOW, 0, SESSION_OUTGOING_WINDOW,
            PEER_RECEIVER_HANDLE, 0, SENDER_CREDIT)))
        note(f"CREDIT_SENT conn={conn_no} handle={PEER_RECEIVER_HANDLE} "
             f"link-credit={SENDER_CREDIT}")
        note(f"CONNECT conn={conn_no}")
        return True

    def _serve(self, conn, conn_no):
        stream = conn.stream
        while True:
            try:
                readable = (stream.pending() > 0 or
                            select.select([stream], [], [], 0.02)[0])
                if not readable:
                    continue
                fr = conn.read_frame()
            except socket.timeout:
                continue
            except (ssl.SSLError, OSError, ValueError):
                return
            if fr is None:
                return
            name = fr["name"]
            if name == "attach":
                report_attach(conn_no, fr)
            elif name == "flow":
                report_flow(conn_no, fr)
            elif name == "transfer":
                parsed = report_outbound(conn_no, fr)
                if parsed is not None and parsed["delivery_id"] is not None:
                    send_accepted(stream, conn_no, parsed["delivery_id"])
            elif name == "disposition":
                report_client_disposition(conn_no, fr)
            elif name == "close":
                note(f"CLOSED conn={conn_no}")
                return
            elif name in ("detach", "end"):
                continue
            else:
                note(f"FRAME conn={conn_no} {name if name else 'unknown'}")


def main(argv):
    if len(argv) == 2 and argv[1] in MODES:
        Peer(argv[1]).run()
        return 0
    note("ERROR bad arguments")
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
