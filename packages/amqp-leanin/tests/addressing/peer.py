#!/usr/bin/env python3
"""Independent loopback peer for the AmqpLeanIn addressing contracts.

The peer binds a TLS listener on 127.0.0.1 with an ephemeral port, prints
`READY <port>`, and completes the AMQP handshake with each accepted connection.
It parses the client's protocol header, open, begin, and the two client attach
frames, reports the parsed wire fields, and makes no assertions. It has no
outcome timer; the client side bounds only setup and liveness with host time.

Fixtures are the repository's fixed PEM files under ../channel/fixtures, read
read-only. The AMQP value and frame codec is loaded read-only from
../client/peer.py.

Report lines (space-separated key=value tokens, stable for the driver):

  READY <port>
  OPEN conn=<n> container-id=<value> hostname=<value>
  ATTACH conn=<n> name=<value> handle=<value> role=<role> \
f4=<value> f5=<value> f6=<value> f7=<value> f8=<value> f9=<value> f10=<value>
  CONNECT <n>
  RESET_DONE
  STATS conns=<n>

A `<value>` token is `absent` when the field list stops before that index,
`null` for AMQP null, `str.<hex>` for a string, `sym.<hex>`, `bin.<hex>`,
`int.<n>`, `bool.true`/`bool.false`, `list.<n>[...]` for a list, or
`described.<descriptor>(<body>)` for a described value. A described source or
target terminus with one string address therefore appears as
`described.int.<descriptor>(list.1[str.<hex>])`.

stdin commands: `RESET` drops the active connections and reports `RESET_DONE`;
`PROBE` reports `STATS conns=<n>`.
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
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# The client peer owns the AMQP codec and frame helpers; it is a read-only
# contract file for its own package.
A1 = _load("addressing_client_peer_codec", _HERE.parent / "client" / "peer.py")

CERT_FILE = _HERE.parent / "channel" / "fixtures" / "trusted-leaf.pem"
KEY_FILE = _HERE.parent / "channel" / "fixtures" / "trusted-leaf-key.pem"

PEER_OPEN_CONTAINER = "amqp-leanin-addressing-peer"
PEER_SENDER_HANDLE = A1.PEER_SENDER_HANDLE
PEER_RECEIVER_HANDLE = A1.PEER_RECEIVER_HANDLE
PEER_SENDER_INITIAL_DELIVERY_COUNT = A1.SENDER_INITIAL_DELIVERY_COUNT
SESSION_INCOMING_WINDOW = A1.PEER_SESSION_INCOMING_WINDOW
SESSION_OUTGOING_WINDOW = A1.PEER_SESSION_OUTGOING_WINDOW
PEER_SENDER_CREDIT = 8

MODES = ("addressing", "reconnect", "host")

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
        return ("described." + value_token(value[1]) + "("
                + value_token(value[2]) + ")")
    if kind == "array":
        items = ",".join(value_token(item) for item in value[2])
        return "array." + str(value[1]) + "." + str(len(value[2])) + "[" + items + "]"
    if kind == "map":
        pairs = ",".join(value_token(k) + ":" + value_token(v)
                         for k, v in value[1])
        return "map." + str(len(value[1])) + "{" + pairs + "}"
    return str(value).replace(" ", "_")


def report_open(conn_no, frame):
    fields = frame["fields"]
    note("OPEN conn=" + str(conn_no)
         + " container-id=" + value_token(A1.field(fields, 1))
         + " hostname=" + value_token(A1.field(fields, 2)))


def report_attach(conn_no, frame):
    fields = frame["fields"]
    parts = [
        "ATTACH conn=" + str(conn_no),
        "name=" + value_token(A1.field(fields, 1)),
        "handle=" + value_token(A1.field(fields, 2)),
        "role=" + A1.role_token(A1.field(fields, 3)),
    ]
    for index in range(4, 11):
        parts.append("f" + str(index) + "="
                     + value_token(A1.field(fields, index)))
    note(" ".join(parts))


class Peer:
    def __init__(self, mode):
        self.mode = mode
        self.lock = threading.Lock()
        self.active = {}
        self.next_conn = 0
        self.context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        self.context.load_cert_chain(str(CERT_FILE), str(KEY_FILE))
        self.context.minimum_version = ssl.TLSVersion.TLSv1_2
        self.listener, self.port = A1.listen_v4()

    def run(self):
        note("READY " + str(self.port))
        threading.Thread(target=self._stdin_loop, daemon=True).start()
        self._accept_loop()

    def _is_active(self, stream):
        with self.lock:
            return stream in self.active

    def _stdin_loop(self):
        for raw in sys.stdin:
            parts = raw.strip().split()
            if not parts:
                continue
            command = parts[0]
            if command == "RESET" and len(parts) == 1:
                with self.lock:
                    commands = list(self.active.values())
                for connection_commands in commands:
                    connection_commands.put("RESET")
            elif command == "PROBE" and len(parts) == 1:
                with self.lock:
                    conns = self.next_conn
                note("STATS conns=" + str(conns))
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
            head = conn.recv_exact(8)
            if head != A1.AMQP_HEADER:
                if self._is_active(stream):
                    note("ERROR conn=" + str(conn_no) + " protocol header not received")
                return
            stream.sendall(A1.AMQP_HEADER)
            opened = conn.read_frame()
            if opened is None or opened["name"] != "open":
                if self._is_active(stream):
                    note("ERROR conn=" + str(conn_no) + " open not received")
                return
            report_open(conn_no, opened)
            stream.sendall(A1.frame(0, A1.open_body(PEER_OPEN_CONTAINER)))
            begun = conn.read_frame()
            if begun is None or begun["name"] != "begin":
                if self._is_active(stream):
                    note("ERROR conn=" + str(conn_no) + " begin not received")
                return
            stream.sendall(A1.frame(0, A1.begin_body(
                0, SESSION_INCOMING_WINDOW, SESSION_OUTGOING_WINDOW)))
            for _ in range(2):
                attached = conn.read_frame()
                if attached is None or attached["name"] != "attach":
                    if self._is_active(stream):
                        note("ERROR conn=" + str(conn_no) + " attach not received")
                    return
                report_attach(conn_no, attached)
            stream.sendall(A1.frame(0, A1.attach_body(
                "receive", PEER_SENDER_HANDLE, False,
                PEER_SENDER_INITIAL_DELIVERY_COUNT)))
            stream.sendall(A1.frame(0, A1.attach_body(
                "send", PEER_RECEIVER_HANDLE, True)))
            stream.sendall(A1.frame(0, A1.flow_body(
                0, SESSION_INCOMING_WINDOW, 0, SESSION_OUTGOING_WINDOW,
                PEER_RECEIVER_HANDLE, 0, PEER_SENDER_CREDIT)))
            note("CONNECT " + str(conn_no))
            stream.settimeout(None)
            self._serve(conn, commands)
        except Exception:
            if self._is_active(stream):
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
            except socket.timeout:
                continue
            except Exception:
                return


def main(argv):
    if len(argv) == 2 and argv[1] in MODES:
        Peer(argv[1]).run()
        return 0
    note("ERROR bad arguments")
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
