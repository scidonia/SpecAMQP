#!/usr/bin/env python3
"""Independent loopback peer for the AmqpLeanIn message behavior contracts.

The peer binds a TLS listener on 127.0.0.1 with an ephemeral port, prints
`READY <port>`, and drives one fixed scenario mode: `ms1`, `ms2`, `ms3`, or
`ms4`. It parses the caller's protocol frames, reports the parsed message
sections and sent fixtures, and makes no assertions. It has no outcome timer;
socket and host bounds only limit setup and liveness.

The fixed PEM files under ../channel/fixtures/ are read read-only. The client
peer's connection and frame helpers are loaded read-only from ../client/peer.py.
Message section octets are parsed and encoded with the AMQP 1.0 value grammar
below, which keeps integer widths and map item counts exact so the driver can
bind decoded sections and raw values.

Report lines (space-separated tokens, stable for the driver):

  READY <port>
  CONNECT <n>
  SECTIONS <id> <tag-hex> <format> <count> <section-hex> ...
  INBOUND <id> <tag-hex> <payload-hex>
  DISPOSITION role=<role> first=<n> last=<n> settled=<bool> state=<marker> octets=<n>
  RESET_DONE
  STATS attempts=<n> conns=<n>
  FRAME close

Peer stdin commands:

  RESET  drop the active connection of mode `ms4` and report `RESET_DONE`
  PROBE  report `STATS attempts=<n> conns=<n>`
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

# Loading the client peer read-only must not write bytecode caches into the
# existing tests/client contract directory.
sys.dont_write_bytecode = True

_HERE = pathlib.Path(__file__).resolve().parent


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


A1 = _load("message_client_peer_codec", _HERE.parent / "client" / "peer.py")

CERT_FILE = _HERE.parent / "channel" / "fixtures" / "trusted-leaf.pem"
KEY_FILE = _HERE.parent / "channel" / "fixtures" / "trusted-leaf-key.pem"

PEER_SENDER_HANDLE = A1.PEER_SENDER_HANDLE
PEER_RECEIVER_HANDLE = A1.PEER_RECEIVER_HANDLE

HEADER_DESCRIPTOR = 112
DELIVERY_ANNOTATIONS_DESCRIPTOR = 113
MESSAGE_ANNOTATIONS_DESCRIPTOR = 114
PROPERTIES_DESCRIPTOR = 115
APPLICATION_PROPERTIES_DESCRIPTOR = 116
DATA_DESCRIPTOR = 117
UNKNOWN_SECTION_DESCRIPTOR = 250

MODES = ("ms1", "ms2", "ms3", "ms4")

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


# --- Fixed payload octets --------------------------------------------------


def fixed_payload(size, mul, add):
    return bytes((i * mul + add) % 256 for i in range(size))


PAYLOAD_MS1 = fixed_payload(29, 17, 5)
PAYLOAD_MS3_A = fixed_payload(17, 11, 3)
PAYLOAD_MS3_B = fixed_payload(23, 19, 7)
PAYLOAD_MS3_C = fixed_payload(13, 7, 1)


# --- AMQP 1.0 value encoders for the fixed fixtures ------------------------


def enc_uint(n):
    return A1.enc_uint(n)


def enc_ulong(n):
    if n < 256:
        return b"\x53" + bytes([n])
    return b"\x80" + n.to_bytes(8, "big")


def enc_int(n):
    return b"\x71" + n.to_bytes(4, "big", signed=True)


def enc_long(n):
    return b"\x81" + n.to_bytes(8, "big", signed=True)


def enc_timestamp(ms):
    return b"\x83" + ms.to_bytes(8, "big", signed=True)


def enc_map(pairs):
    body = b"".join(key + value for key, value in pairs)
    count = 2 * len(pairs)
    if len(body) + 1 < 256 and count < 256:
        return b"\xc1" + bytes([len(body) + 1, count]) + body
    return (b"\xd1" + (len(body) + 4).to_bytes(4, "big")
            + count.to_bytes(4, "big") + body)


def section(descriptor, body):
    return A1.enc_described(descriptor, body)


# --- Type-preserving reader for section boundaries and values --------------


def _need(data, off, count):
    if off + count > len(data):
        raise ValueError("value runs past the buffer")
    return int.from_bytes(data[off:off + count], "big", signed=False), off + count


def _signed(data, off, count):
    if off + count > len(data):
        raise ValueError("value runs past the buffer")
    return int.from_bytes(data[off:off + count], "big", signed=True), off + count


def read_value(data, off):
    if off >= len(data):
        raise ValueError("value past the end of the buffer")
    code = data[off]
    off += 1
    if code == 0x40:
        return ("null",), off
    if code == 0x41:
        return ("boolean", True), off
    if code == 0x42:
        return ("boolean", False), off
    if code == 0x56:
        n, off = _need(data, off, 1)
        return ("boolean", n != 0), off
    if code == 0x43:
        return ("uint", 0), off
    if code == 0x52:
        n, off = _need(data, off, 1)
        return ("uint", n), off
    if code == 0x70:
        n, off = _need(data, off, 4)
        return ("uint", n), off
    if code == 0x44:
        return ("ulong", 0), off
    if code == 0x53:
        n, off = _need(data, off, 1)
        return ("ulong", n), off
    if code == 0x80:
        n, off = _need(data, off, 8)
        return ("ulong", n), off
    if code == 0x50:
        n, off = _need(data, off, 1)
        return ("ubyte", n), off
    if code == 0x60:
        n, off = _need(data, off, 2)
        return ("ushort", n), off
    if code == 0x51:
        n, off = _signed(data, off, 1)
        return ("byte", n), off
    if code == 0x61:
        n, off = _signed(data, off, 2)
        return ("short", n), off
    if code == 0x54:
        n, off = _signed(data, off, 1)
        return ("int", n), off
    if code == 0x71:
        n, off = _signed(data, off, 4)
        return ("int", n), off
    if code == 0x55:
        n, off = _signed(data, off, 1)
        return ("long", n), off
    if code == 0x81:
        n, off = _signed(data, off, 8)
        return ("long", n), off
    if code == 0x83:
        n, off = _signed(data, off, 8)
        return ("timestamp", n), off
    if code == 0x98:
        if off + 16 > len(data):
            raise ValueError("uuid runs past the buffer")
        return ("uuid", data[off:off + 16]), off + 16
    if code in (0xA0, 0xA1, 0xA3):
        size, off = _need(data, off, 1)
        if off + size > len(data):
            raise ValueError("variable value runs past the buffer")
        payload = data[off:off + size]
        off += size
        if code == 0xA0:
            return ("binary", payload), off
        text = payload.decode("utf-8")
        return ("string" if code == 0xA1 else "symbol", text), off
    if code in (0xB0, 0xB1, 0xB3):
        size, off = _need(data, off, 4)
        if off + size > len(data):
            raise ValueError("variable value runs past the buffer")
        payload = data[off:off + size]
        off += size
        if code == 0xB0:
            return ("binary", payload), off
        text = payload.decode("utf-8")
        return ("string" if code == 0xB1 else "symbol", text), off
    if code == 0x45:
        return ("list", []), off
    if code in (0xC0, 0xD0):
        width = 1 if code == 0xC0 else 4
        size, off = _need(data, off, width)
        end = off + size
        count, off = _need(data, off, width)
        items = []
        for _ in range(count):
            item, off = read_value(data, off)
            items.append(item)
        if off != end:
            raise ValueError("list size disagrees with its items")
        return ("list", items), end
    if code in (0xC1, 0xD1):
        width = 1 if code == 0xC1 else 4
        size, off = _need(data, off, width)
        end = off + size
        count, off = _need(data, off, width)
        if count % 2 != 0:
            raise ValueError("map item count is odd")
        pairs = []
        for _ in range(count // 2):
            key, off = read_value(data, off)
            value, off = read_value(data, off)
            pairs.append((key, value))
        if off != end:
            raise ValueError("map size disagrees with its pairs")
        return ("map", pairs), end
    if code == 0x00:
        descriptor, off = read_value(data, off)
        value, off = read_value(data, off)
        return ("described", descriptor, value), off
    raise ValueError(f"unsupported AMQP type code 0x{code:02x}")


def split_sections(payload):
    sections = []
    off = 0
    while off < len(payload):
        start = off
        value, off = read_value(payload, off)
        if value[0] != "described":
            raise ValueError("message section is not a described value")
        sections.append(payload[start:off])
    return sections


# --- Fixed message fixtures ------------------------------------------------


def header_body(durable, priority, ttl, first_acquirer, delivery_count):
    return A1.enc_list([
        A1.enc_bool(durable),
        A1.enc_ubyte(priority),
        enc_uint(ttl),
        A1.enc_bool(first_acquirer),
        enc_uint(delivery_count),
    ])


def delivery_annotations_body():
    return enc_map([
        (A1.enc_sym("x-opt-sequence-number"), enc_ulong(42)),
        (enc_ulong(12345), A1.enc_str("reserved key")),
        (A1.enc_sym("x-custom-key"), A1.enc_bool(True)),
    ])


def message_annotations_body():
    return enc_map([
        (enc_ulong(99), A1.enc_sym("annotation value")),
        (A1.enc_sym("x-message-key"), enc_int(-7)),
    ])


def base_properties_body():
    return A1.enc_list([
        A1.enc_str("ms1-message"),
        A1.enc_bin(b"\x01\x02\x03"),
        A1.enc_str("orders"),
        A1.enc_str("order created"),
        A1.enc_str("replies"),
        A1.enc_str("ms1-correlation"),
        A1.enc_sym("application/json"),
        A1.enc_sym("identity"),
        enc_timestamp(1700000000000),
        enc_timestamp(1700000001000),
        A1.enc_str("group-1"),
        enc_uint(5),
        A1.enc_str("group-1"),
    ])


def base_application_properties_body():
    return enc_map([
        (A1.enc_str("text"), A1.enc_str("value")),
        (A1.enc_str("uint"), enc_uint(7)),
        (A1.enc_str("ulong"), enc_ulong(9)),
        (A1.enc_str("long"), enc_long(-3)),
        (A1.enc_str("flag"), A1.enc_bool(True)),
        (A1.enc_str("bytes"), A1.enc_bin(b"\x01\x02\x03")),
    ])


def base_sections_bytes(data_payload):
    return b"".join([
        section(DELIVERY_ANNOTATIONS_DESCRIPTOR, delivery_annotations_body()),
        section(MESSAGE_ANNOTATIONS_DESCRIPTOR, message_annotations_body()),
        section(PROPERTIES_DESCRIPTOR, base_properties_body()),
        section(APPLICATION_PROPERTIES_DESCRIPTOR,
                base_application_properties_body()),
        section(UNKNOWN_SECTION_DESCRIPTOR,
                A1.enc_list([A1.enc_str("opaque"), A1.enc_bin(b"\x09\x09")])),
        section(DATA_DESCRIPTOR, A1.enc_bin(data_payload)),
    ])


MSG_EPOCH1 = (section(HEADER_DESCRIPTOR,
                      header_body(True, 7, 30000, True, 0))
              + base_sections_bytes(PAYLOAD_MS1))
MSG_EPOCH2 = (section(HEADER_DESCRIPTOR,
                      header_body(True, 7, 30000, False, 1))
              + base_sections_bytes(PAYLOAD_MS1))


def ms3_properties_body():
    return A1.enc_list([
        A1.enc_str("ms3-b"),
        A1.enc_bin(b"\x07\x08"),
        A1.enc_str("orders"),
        A1.enc_str("ms3 subject"),
        A1.enc_str("replies"),
        A1.enc_str("ms3-corr"),
        A1.enc_sym("application/json"),
        A1.enc_sym("identity"),
        enc_timestamp(1700000000000),
        enc_timestamp(1700000001000),
        A1.enc_str("ms3-group"),
        enc_uint(0),
        A1.enc_str("ms3-group-reply"),
    ])


def ms3_application_properties_body():
    return enc_map([
        (A1.enc_str("zero"), enc_uint(0)),
        (A1.enc_str("false"), A1.enc_bool(False)),
        (A1.enc_str("null-value"), A1.enc_null()),
        (A1.enc_sym("wrong"), A1.enc_str("symbol-key-value")),
        (A1.enc_str("wrong"), A1.enc_str("string-key-value")),
        (A1.enc_sym("symbol-only"), A1.enc_str("no")),
        (A1.enc_str("neighbor"), A1.enc_str("present")),
    ])


def ms3_delivery_annotations_body():
    return enc_map([
        (A1.enc_sym("present"), A1.enc_str("sym-val")),
        (A1.enc_str("present"), A1.enc_str("str-val")),
        (enc_ulong(9), enc_ulong(77)),
        (enc_uint(9), enc_uint(88)),
        (A1.enc_sym("null-key"), A1.enc_null()),
    ])


def ms3_message_annotations_body():
    return enc_map([
        (enc_ulong(7), A1.enc_null()),
        (A1.enc_sym("m-present"), enc_int(-7)),
        (enc_long(7), enc_long(99)),
        (enc_uint(0), A1.enc_str("uint-zero-key")),
        (enc_ulong(0), A1.enc_str("ulong-zero-key")),
        (A1.enc_str("m-symbol-like"), A1.enc_str("string-key-value")),
        (A1.enc_sym("m-symbol-like"), A1.enc_bool(False)),
    ])


MSG_MS3_A = section(DATA_DESCRIPTOR, A1.enc_bin(PAYLOAD_MS3_A))
MSG_MS3_B = b"".join([
    section(HEADER_DESCRIPTOR,
            A1.enc_list([
                A1.enc_bool(True),
                A1.enc_ubyte(7),
                enc_uint(500),
                A1.enc_bool(False),
                enc_uint(0),
            ])),
    section(PROPERTIES_DESCRIPTOR, ms3_properties_body()),
    section(APPLICATION_PROPERTIES_DESCRIPTOR,
            ms3_application_properties_body()),
    section(DELIVERY_ANNOTATIONS_DESCRIPTOR,
            ms3_delivery_annotations_body()),
    section(MESSAGE_ANNOTATIONS_DESCRIPTOR,
            ms3_message_annotations_body()),
    section(DATA_DESCRIPTOR, A1.enc_bin(PAYLOAD_MS3_B)),
])
MSG_MS3_C = b"".join([
    section(HEADER_DESCRIPTOR,
            A1.enc_list([A1.enc_bool(True), A1.enc_ubyte(7), A1.enc_null()])),
    section(PROPERTIES_DESCRIPTOR, A1.enc_list([A1.enc_null()] * 7)),
    section(DATA_DESCRIPTOR, A1.enc_bin(PAYLOAD_MS3_C)),
])


# --- Sending and reporting -------------------------------------------------


def send_payload_transfer(conn, handle, delivery_id, tag, payload):
    conn.stream.sendall(A1.frame(
        0, A1.transfer_body(handle, delivery_id, tag, False), payload))
    conn.note(f"INBOUND {delivery_id} {tag.hex()} {payload.hex()}")


def report_sections(conn, transfer):
    fields = transfer["fields"]
    delivery_id = A1.int_of(A1.field(fields, 2))
    tag = A1.field(fields, 3)
    tag_hex = tag[1].hex() if tag and tag[0] == "bin" else "?"
    message_format = A1.int_of(A1.field(fields, 4))
    payload = transfer["payload"]
    sections = split_sections(payload)
    parts = ["SECTIONS", str(delivery_id), tag_hex, str(message_format),
             str(len(sections))]
    parts.extend(section_hex.hex() for section_hex in sections)
    conn.note(" ".join(parts))
    return payload


def report_client_frame(conn, frame, report_dispositions):
    name = frame["name"]
    if name == "disposition" and report_dispositions:
        A1.report_disposition(conn, frame)
    elif name == "close":
        conn.note("FRAME close")
    elif name == "transfer":
        report_sections(conn, frame)


# --- Modes -----------------------------------------------------------------


def mode_ms1(conn):
    A1.amqp_handshake(conn, record=False)
    transfer = A1.read_until_name(conn, "transfer")
    if transfer is None:
        return
    payload = report_sections(conn, transfer)
    send_payload_transfer(conn, PEER_SENDER_HANDLE, 0,
                          b"\x00\x00\x00\x00", payload)
    while True:
        frame = conn.read_frame()
        if frame is None:
            break
        report_client_frame(conn, frame, True)
        if frame["name"] == "close":
            break


def mode_ms2(conn):
    A1.amqp_handshake(conn, record=False)
    send_payload_transfer(conn, PEER_SENDER_HANDLE, 0,
                          b"\x00\x00\x00\x00", MSG_EPOCH1)
    while True:
        frame = conn.read_frame()
        if frame is None:
            return
        if frame["name"] == "disposition":
            A1.report_disposition(conn, frame)
            break
        if frame["name"] == "close":
            return
    send_payload_transfer(conn, PEER_SENDER_HANDLE, 1,
                          b"\x00\x00\x00\x01", MSG_EPOCH2)
    while True:
        frame = conn.read_frame()
        if frame is None:
            break
        report_client_frame(conn, frame, True)
        if frame["name"] == "close":
            break


def mode_ms3(conn):
    A1.amqp_handshake(conn, record=False)
    send_payload_transfer(conn, PEER_SENDER_HANDLE, 0,
                          b"\x00\x00\x00\x00", MSG_MS3_A)
    send_payload_transfer(conn, PEER_SENDER_HANDLE, 1,
                          b"\x00\x00\x00\x01", MSG_MS3_B)
    send_payload_transfer(conn, PEER_SENDER_HANDLE, 2,
                          b"\x00\x00\x00\x02", MSG_MS3_C)
    while True:
        frame = conn.read_frame()
        if frame is None:
            break
        report_client_frame(conn, frame, True)
        if frame["name"] == "close":
            break


class Peer4:
    def __init__(self):
        self.lock = threading.Lock()
        self.active = {}
        self.attempts = 0
        self.conns = 0
        self.context = A1.server_context()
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
            if parts[0] == "RESET" and len(parts) == 1:
                with self.lock:
                    queues = list(self.active.values())
                for commands in queues:
                    commands.put("RESET")
            elif parts[0] == "PROBE" and len(parts) == 1:
                with self.lock:
                    attempts = self.attempts
                    conns = self.conns
                note(f"STATS attempts={attempts} conns={conns}")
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
            with self.lock:
                self.attempts += 1
                attempt = self.attempts
            threading.Thread(target=self._handle,
                             args=(sock, attempt), daemon=True).start()

    def _handle(self, sock, attempt):
        try:
            sock.settimeout(A1.SOCKET_TIMEOUT)
            stream = self.context.wrap_socket(sock, server_side=True)
        except Exception:
            close_quietly(sock)
            return
        conn = A1.Conn(stream)
        commands = queue.Queue()
        try:
            A1.amqp_handshake(conn, record=False)
            with self.lock:
                self.conns += 1
                conn_no = self.conns
                self.active[stream] = commands
            note(f"CONNECT {conn_no}")
            if conn_no == 1:
                send_payload_transfer(conn, PEER_SENDER_HANDLE, 0,
                                      b"\x00\x00\x00\x00", MSG_EPOCH1)
            else:
                send_payload_transfer(conn, PEER_SENDER_HANDLE, 0,
                                      b"\x00\x00\x00\x00", MSG_EPOCH2)
            self._serve(conn, commands)
        except Exception:
            pass
        finally:
            with self.lock:
                self.active.pop(stream, None)
            close_quietly(stream)

    def _serve(self, conn, commands):
        while True:
            try:
                command = commands.get_nowait()
            except queue.Empty:
                command = None
            if command == "RESET":
                try:
                    conn.stream.setsockopt(
                        socket.SOL_SOCKET, socket.SO_LINGER,
                        struct.pack("ii", 1, 0))
                except OSError:
                    pass
                note("RESET_DONE")
                return
            try:
                readable = (conn.stream.pending() > 0 or
                            select.select([conn.stream], [], [], 0.02)[0])
                if readable:
                    frame = conn.read_frame()
                    if frame is None:
                        return
                    if frame["name"] == "close":
                        note("FRAME close")
                        return
            except socket.timeout:
                continue
            except Exception:
                return


def run(mode):
    if mode == "ms4":
        Peer4().run()
        return 0
    ctx = A1.server_context()
    srv, port = A1.listen_v4()
    note("READY " + str(port))
    try:
        conn = A1.accept_tls(srv, ctx, report_connection=False)
        if conn is None:
            return 0
        try:
            {"ms1": mode_ms1, "ms2": mode_ms2, "ms3": mode_ms3}[mode](conn)
        except (ssl.SSLEOFError, OSError, ValueError, IndexError) as exc:
            conn.note(f"ERROR {type(exc).__name__}: {exc}")
        finally:
            conn.close()
        return 0
    finally:
        srv.close()


def main(argv):
    if len(argv) == 2 and argv[1] in MODES:
        return run(argv[1])
    note("ERROR bad arguments")
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
