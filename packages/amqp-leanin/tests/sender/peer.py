#!/usr/bin/env python3
"""Independent loopback peer for the AmqpLeanIn sender-only contracts SE1-SE3.

The peer binds a TLS listener on 127.0.0.1 with an OS-assigned ephemeral port,
prints `READY <port>`, completes the SASL and/or AMQP dialogue with each
accepted connection, parses the caller's actual frames and outbound message
sections, and reports what it observed as one flushed line per event. It makes
no assertions and has no outcome timer; socket timeouts only bound setup and
liveness.

The AMQP value and frame codec is loaded read-only from ../client/peer.py with
bytecode writing disabled. The fixed PEM fixtures under ../channel/fixtures/
are read read-only.

Connection scripts, selected by mode and connection number:

  se1   connection 1 is a sender-only Service Bus-profile client connection
        with the SASL Service Bus mechanism list and PLAIN exchange;
        connections 2 and later are default two-link control connections.
  se2   connections 1 and 2 are sender-only supervisor epochs; connections 3
        and later are default two-link control connections.
  se3   connection 1 is the default host source; connection 2 is the
        sender-only host source. The caller pairs connections by the parsed
        OPEN hostname.

Report vocabulary (stable key=value or fixed token fields):

  READY <port>
  MECHANISMS conn=<n> list=MSSBCBS,PLAIN,ANONYMOUS,EXTERNAL
  SASL_INIT conn=<n> mechanism=<name> len=<n>    (never credential bytes)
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
  DISPOSITION_SENT conn=<n> role=receiver first=<int> last=<int> settled=<true> state=<marker>
  CLIENT_DISPOSITION conn=<n> role=<sender|receiver> first=<int> last=<int> settled=<true|false> state=<marker>
  FRAME conn=<n> <performative>
  RESET_DONE conn=<n>
  CLOSED conn=<n>

A `<value>` token is `absent` when the field list stops before that index,
`null` for AMQP null, `bool.true`/`bool.false`, `int.<n>`, `str.<hex>`,
`sym.<hex>`, `bin.<hex>`, `list.<n>[...]`, `map.<n>{...}`, or
`described.<descriptor>(<body>)`. A described source or target terminus with
one string address therefore appears as
`described.int.<descriptor>(list.1[str.<hex>])`. The application-properties
token is `none` for an empty map, else `key:value` pairs separated by `|`.

Standard input commands: `RESET` drops the active connections, each reporting
`RESET_DONE conn=<n>`.
"""

import importlib.util
import pathlib
import queue
import select
import socket
import ssl
import struct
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
A1 = _load("sender_client_peer_codec", _HERE.parent / "client" / "peer.py")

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

PEER_OPEN_CONTAINER = "amqp-leanin-sender-peer"
PEER_SENDER_HANDLE = A1.PEER_SENDER_HANDLE
PEER_RECEIVER_HANDLE = A1.PEER_RECEIVER_HANDLE
PEER_SENDER_INITIAL_DELIVERY_COUNT = A1.SENDER_INITIAL_DELIVERY_COUNT
SESSION_INCOMING_WINDOW = A1.PEER_SESSION_INCOMING_WINDOW
SESSION_OUTGOING_WINDOW = A1.PEER_SESSION_OUTGOING_WINDOW
SENDER_CREDIT = 8

SB_MECHANISMS = ("MSSBCBS", "PLAIN", "ANONYMOUS", "EXTERNAL")

PROPERTIES_DESCRIPTOR = 0x73
APPLICATION_PROPERTIES_DESCRIPTOR = 0x74
DATA_DESCRIPTOR = 0x75

SECTION_NAMES = {
    0x70: "header",
    0x71: "delivery-annotations",
    0x72: "message-annotations",
    0x73: "properties",
    0x74: "application-properties",
    0x75: "data",
    0x76: "amqp-sequence",
    0x77: "amqp-value",
}

MODES = ("se1", "se2", "se3")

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


def value_token(value):
    if value is None:
        return "absent"
    kind = value[0]
    if kind == "null":
        return "null"
    if kind == "bool":
        return "bool.true" if value[1] else "bool.false"
    if kind == "int":
        return "int." + str(value[1])
    if kind == "str":
        return "str." + value[1].encode("utf-8").hex()
    if kind == "sym":
        return "sym." + value[1].encode("utf-8").hex()
    if kind == "bin":
        return "bin." + value[1].hex()
    if kind == "list":
        items = ",".join(value_token(item) for item in value[1])
        return "list." + str(len(value[1])) + "[" + items + "]"
    if kind == "described":
        return ("described." + value_token(value[1])
                + "(" + value_token(value[2]) + ")")
    if kind == "map":
        pairs = "|".join(value_token(k) + ":" + value_token(v)
                         for k, v in value[1])
        return "map." + str(len(value[1])) + "{" + pairs + "}"
    if kind == "array":
        items = ",".join(value_token(item) for item in value[2])
        return ("array." + str(value[1]) + "." + str(len(value[2]))
                + "[" + items + "]")
    return str(value).replace(" ", "_")


def enc_sym_array(symbols):
    """Encode a `multiple symbol` field value: array8 of symbol8 elements."""
    encoded = [name.encode("utf-8") for name in symbols]
    body = b"\xa3" + b"".join(bytes([len(item)]) + item for item in encoded)
    return b"\xe0" + bytes([len(body) + 1, len(symbols)]) + body


def show_int(value):
    return "-" if value is None else str(value)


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
        value, off = A1.read_value(payload, off)
        if value[0] != "described":
            section_types.append("raw")
            continue
        code = A1.int_of(value[1])
        section_types.append(SECTION_NAMES.get(code, "code:" + str(code)))
        body = value[2]
        if code == PROPERTIES_DESCRIPTOR:
            items = body[1] if body and body[0] == "list" else []
            message_id = value_token(A1.field(items, 1))
            content_type = value_token(A1.field(items, 7))
        elif code == APPLICATION_PROPERTIES_DESCRIPTOR:
            pairs = body[1] if body and body[0] == "map" else []
            for key, item in pairs:
                app_parts.append(value_token(key) + ":" + value_token(item))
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


def report_open(conn_no, frame):
    fields = frame["fields"]
    note("OPEN conn=" + str(conn_no)
         + " container-id=" + value_token(A1.field(fields, 1))
         + " hostname=" + value_token(A1.field(fields, 2)))


def report_attach(conn_no, frame):
    fields = frame["fields"]
    handle = A1.int_of(A1.field(fields, 2))
    note("ATTACH conn=" + str(conn_no)
         + " name=" + value_token(A1.field(fields, 1))
         + " handle=" + show_int(handle)
         + " role=" + A1.bool_token(A1.field(fields, 3))
         + " source=" + value_token(A1.field(fields, 6))
         + " target=" + value_token(A1.field(fields, 7)))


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


class Peer:
    def __init__(self, mode):
        self.mode = mode
        self.lock = threading.Lock()
        self.active = {}
        self.next_conn = 0
        self.context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        self.context.load_cert_chain(str(CERT_FILE), str(KEY_FILE))
        self.context.load_verify_locations(cafile=str(CA_FILE))
        self.context.minimum_version = ssl.TLSVersion.TLSv1_2
        self.listener, self.port = A1.listen_v4()

    def connection_role(self, conn_no):
        """Return `(sasl, sender_only)` for this connection number."""
        if self.mode == "se1":
            return conn_no == 1, conn_no == 1
        if self.mode == "se2":
            return False, conn_no <= 2
        if self.mode == "se3":
            return False, conn_no != 1
        raise ValueError(self.mode)

    def run(self):
        note("READY " + str(self.port))
        threading.Thread(target=self._stdin_loop, daemon=True).start()
        self._accept_loop()

    def _stdin_loop(self):
        for raw in sys.stdin:
            parts = raw.strip().split()
            if not parts:
                continue
            if parts == ["RESET"]:
                with self.lock:
                    commands = list(self.active.values())
                for command_queue in commands:
                    command_queue.put("RESET")
            else:
                note("ERROR unknown command " + raw.strip())

    def _accept_loop(self):
        self.listener.settimeout(0.2)
        while True:
            try:
                sock, _ = self.listener.accept()
            except socket.timeout:
                continue
            except OSError:
                return
            threading.Thread(target=self._handle, args=(sock,), daemon=True).start()

    def _handle(self, sock):
        try:
            sock.settimeout(A1.SOCKET_TIMEOUT)
            stream = self.context.wrap_socket(
                sock, server_side=True, suppress_ragged_eofs=False)
        except Exception:
            close_quietly(sock)
            return
        commands = queue.Queue()
        with self.lock:
            self.next_conn += 1
            conn_no = self.next_conn
            self.active[stream] = commands
        conn = A1.Conn(stream)
        try:
            if self._handshake(conn, conn_no):
                self._serve(conn, conn_no, commands)
        except (ssl.SSLError, OSError, ValueError):
            pass
        finally:
            with self.lock:
                self.active.pop(stream, None)
            close_quietly(stream)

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
        response_len = len(response[1]) if response and response[0] == "bin" else 0
        note(f"SASL_INIT conn={conn_no} mechanism={mechanism} len={response_len}")
        accepted = mechanism == "PLAIN" and response_len > 0
        code = 0 if accepted else 1
        stream.sendall(A1.sasl_frame(A1.enc_described(
            SASL_OUTCOME, A1.enc_list([A1.enc_ubyte(code)]))))
        note(("AUTH_ACCEPTED" if accepted else "AUTH_REFUSED")
             + f" conn={conn_no}")
        return accepted

    def _handshake(self, conn, conn_no):
        stream = conn.stream
        sasl, sender_only = self.connection_role(conn_no)
        if sasl and not self._sasl_exchange(conn, conn_no):
            return False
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
        for _ in range(1 if sender_only else 2):
            attached = conn.read_frame()
            if attached is None or attached["name"] != "attach":
                note(f"ERROR conn={conn_no} attach")
                return False
            report_attach(conn_no, attached)
        if sender_only:
            stream.sendall(A1.frame(0, A1.attach_body(
                "send", PEER_RECEIVER_HANDLE, True)))
        else:
            stream.sendall(A1.frame(0, A1.attach_body(
                "receive", PEER_SENDER_HANDLE, False,
                PEER_SENDER_INITIAL_DELIVERY_COUNT)))
            stream.sendall(A1.frame(0, A1.attach_body(
                "send", PEER_RECEIVER_HANDLE, True)))
        stream.sendall(A1.frame(0, A1.flow_body(
            0, SESSION_INCOMING_WINDOW, 0, SESSION_OUTGOING_WINDOW,
            PEER_RECEIVER_HANDLE, 0, SENDER_CREDIT)))
        note(f"CREDIT_SENT conn={conn_no} handle={PEER_RECEIVER_HANDLE} "
             f"link-credit={SENDER_CREDIT}")
        note(f"CONNECT conn={conn_no}")
        return True

    def _reset(self, stream):
        try:
            stream.setsockopt(
                socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
        except OSError:
            pass
        close_quietly(stream)

    def _serve(self, conn, conn_no, commands):
        stream = conn.stream
        while True:
            try:
                command = commands.get_nowait()
            except queue.Empty:
                command = None
            if command == "RESET":
                self._reset(stream)
                note(f"RESET_DONE conn={conn_no}")
                return
            if command is not None:
                note(f"ERROR conn={conn_no} command={command}")
                return
            try:
                readable = (conn.stream.pending() > 0 or
                            select.select([conn.stream], [], [], 0.02)[0])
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
