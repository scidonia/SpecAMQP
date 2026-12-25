#!/usr/bin/env python3
"""Independent loopback peer for the supervisor behavior contracts.

The compiled caller owns every assertion. This peer binds one loopback TLS
listener on 127.0.0.1 port 0 for the whole run, parses the caller's protocol
headers, AMQP frames, and SASL frames, and reports what it observed as one
flushed line per event. It contains no assertion and no outcome timer; socket
timeouts only bound liveness so a peer that cannot complete its part reports a
diagram event instead of hanging the caller.

The AMQP and SASL codecs are loaded from the client and auth contract peers by
path and reused read-only. The fixed PEM fixtures under ../channel/fixtures/
are read-only.

Report vocabulary (stable line shapes):

  READY <port>
  ATTEMPT <n> TLS
  ATTEMPT <n> DROP
  ATTEMPT <n> NO-AMQP
  PROTOCOL ok
  OPEN ok
  BEGIN ok
  ATTACH <name> <handle> <role>        client Attach in arrival order;
                                       role false = sender, true = receiver
  CREDIT_SENT <window> <credit>
  CONNECT <n>                          nth parsed AMQP session
  INBOUND <delivery-id> <tag-hex> <payload-hex>
  OUTBOUND <delivery-id> <tag-hex> <message-format> <data-hex> <other-sections>
  DISPOSITION <role> <first> <last> <settled> <state>       client disposition
  DISPOSITION_SENT <role> <first> <last> <settled> <state>  peer disposition
  SASL_INIT <mechanism> len=<n>        never credential bytes
  AUTH_ACCEPTED
  AUTH_REFUSED
  RESET_DONE
  CLEAN_CLOSE_SENT
  FAULT_SENT
  STATS attempts=<n> conns=<n> dispositions=<n>
  TRANSFER_COUNT <data-hex> <n>
  WAIT observed=<event|timeout> attempts=<n> conns=<n>

Commands read from standard input, one per line:

  RESET                 reset the active connection and report RESET_DONE
  FAULT                 send the malformed 4-octet frame and report FAULT_SENT
  PROBE                 report the current counters as STATS
  COUNT <data-hex>      report parsed Transfers carrying that Data payload
  WAIT <attempts> <conns> <ms>
                        wait for an attempt or parsed connection beyond the
                        supplied baseline, or timeout, then report WAIT

Modes, selected by the first argument:

  sc1   first session waits for RESET; attempt 2 completes and sends
         S2C1:replacement
  sc2   first session waits for RESET; attempts 2..6 drop after the 8-octet
         protocol header; attempt 7 sends S2C2:recovered; RESET on attempt 7
         leads to attempt 8 sending S2C2:recovered-again
  sc3   first session waits for RESET; attempt 2 sends S2C3:replacement
  sc4   first session waits for RESET; attempt 2 sends S2C4:replacement
  sc5   attempt 1 settles the first Transfer, sends S2C5:barrier, then waits
         for RESET; attempt 2 sends S2C5:replacement
  sc6   attempt 1 sends unsettled S2C6:old; attempt 2 sends unsettled
         S2C6:new
  sc7   attempt 1 reports Transfers without dispositions and waits for RESET;
         attempt 2 sends S2C7:replacement
  sc8   attempt 1 settles two Transfers then sends S2C8:barrier1; attempt 2
         settles one Transfer then sends S2C8:barrier2
  sc9   first session waits for RESET; later attempts, if any, complete
  sc10  first session waits for FAULT and sends the malformed frame; later
         attempts, if any, complete
  sc11  attempt 1 sends a clean AMQP Close and keeps reading; attempt 2 sends
         S2C11:replacement
  sc12  attempt 1 accepts SASL PLAIN then does the AMQP handshake; attempt 2
         refuses SASL with sasl-code 1
  sc13  every attempt reads application bytes expecting none and reports
         NO-AMQP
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
import time

_HERE = pathlib.Path(__file__).resolve().parent


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# The client peer owns the AMQP codec and the auth peer owns the SASL frames;
# both are read-only contract files for their own packages.
A1 = _load("s2_client_peer_codec", _HERE.parent / "client" / "peer.py")
A2 = _load("s2_auth_peer_codec", _HERE.parent / "auth" / "peer.py")

PROTOCOL_HEADER = A1.AMQP_HEADER
SASL_HEADER = A2.SASL_HEADER
CLOSE_DESCRIPTOR = 0x18

PEER_SENDER_HANDLE = 30
PEER_RECEIVER_HANDLE = 20
SESSION_INCOMING_WINDOW = 64
SESSION_OUTGOING_WINDOW = 64
LINK_CREDIT = 8

CERT_FILE = _HERE.parent / "channel" / "fixtures" / "trusted-leaf.pem"
KEY_FILE = _HERE.parent / "channel" / "fixtures" / "trusted-leaf-key.pem"

SC2_DROP_ATTEMPTS = range(2, 7)

_note_lock = threading.Lock()


def note(line):
    with _note_lock:
        print(line, flush=True)


def diag(line):
    print(line, file=sys.stderr, flush=True)


def recv_exact(stream, count):
    data = b""
    while len(data) < count:
        chunk = stream.recv(count - len(data))
        if not chunk:
            return None
        data += chunk
    return data


def close_quietly(obj):
    if obj is None:
        return
    try:
        obj.close()
    except OSError:
        pass


class Counters:
    """Attempt, parsed-connection, and disposition counters under one lock."""

    def __init__(self):
        self.cond = threading.Condition()
        self.conns = 0
        self.attempts = 0
        self.dispositions = 0

    def next_attempt(self):
        with self.cond:
            self.attempts += 1
            attempt = self.attempts
            self.cond.notify_all()
            return attempt

    def connected(self):
        with self.cond:
            self.conns += 1
            conns = self.conns
            self.cond.notify_all()
            return conns

    def disposition_parsed(self):
        with self.cond:
            self.dispositions += 1
            self.cond.notify_all()

    def snapshot(self):
        with self.cond:
            return self.conns, self.attempts, self.dispositions

    def wait_beyond(self, attempts, conns, timeout_s):
        deadline = time.monotonic() + timeout_s
        with self.cond:
            while True:
                if self.attempts > attempts or self.conns > conns:
                    return self.snapshot()
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    return self.snapshot()
                self.cond.wait(remaining)


class Peer:
    def __init__(self, mode):
        self.mode = mode
        self.counters = Counters()
        self.commands = queue.Queue()
        self.dispatch_queue = queue.Queue()
        self.transfer_lock = threading.Lock()
        self.transfer_counts = {}
        self.context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        self.context.load_cert_chain(str(CERT_FILE), str(KEY_FILE))
        self.context.minimum_version = ssl.TLSVersion.TLSv1_2
        self.listener, self.port = A1.listen_v4()

    # -- process lifecycle -------------------------------------------------

    def run(self):
        note(f"READY {self.port}")
        threading.Thread(target=self._stdin_loop, daemon=True).start()
        threading.Thread(target=self._dispatch_loop, daemon=True).start()
        self._accept_loop()

    def _stdin_loop(self):
        while True:
            line = sys.stdin.readline()
            if not line:
                return
            parts = line.strip().split()
            if not parts:
                continue
            name = parts[0]
            if name == "PROBE":
                self.dispatch_queue.put(("PROBE", None))
            elif name == "WAIT" and len(parts) == 4:
                self.dispatch_queue.put(
                    ("WAIT", (int(parts[1]), int(parts[2]), int(parts[3]))))
            elif name == "COUNT" and len(parts) == 2:
                self.dispatch_queue.put(("COUNT", parts[1]))
            elif name in ("RESET", "FAULT"):
                self.commands.put(name)
            else:
                diag(f"peer ignored command {line.strip()}")

    def _dispatch_loop(self):
        while True:
            command = self.dispatch_queue.get()
            if command is None:
                return
            name, payload = command
            if name == "PROBE":
                conns, attempts, dispositions = self.counters.snapshot()
                note(f"STATS attempts={attempts} conns={conns} "
                     f"dispositions={dispositions}")
            elif name == "WAIT":
                from_attempts, from_conns, millis = payload
                before_attempts = from_attempts
                before_conns = from_conns
                conns, attempts, _ = self.counters.wait_beyond(
                    before_attempts, before_conns, millis / 1000.0)
                observed = ("event"
                            if attempts > before_attempts or conns > before_conns
                            else "timeout")
                note(f"WAIT observed={observed} attempts={attempts} "
                     f"conns={conns}")
            elif name == "COUNT":
                with self.transfer_lock:
                    count = self.transfer_counts.get(payload.lower(), 0)
                note(f"TRANSFER_COUNT {payload.lower()} {count}")

    def _accept_loop(self):
        self.listener.settimeout(0.2)
        while True:
            try:
                conn, _ = self.listener.accept()
            except socket.timeout:
                continue
            except OSError:
                return
            attempt = self.counters.next_attempt()
            threading.Thread(target=self._handle,
                             args=(conn, attempt), daemon=True).start()

    # -- connection lifecycle ---------------------------------------------

    def _handle(self, sock, attempt):
        try:
            sock.settimeout(A1.SOCKET_TIMEOUT)
            stream = self.context.wrap_socket(sock, server_side=True)
        except Exception as exc:  # noqa: BLE001 - reported to stderr only
            diag(f"peer attempt {attempt} TLS failed: {type(exc).__name__}")
            close_quietly(sock)
            return
        note(f"ATTEMPT {attempt} TLS")
        conn = A1.Conn(stream)
        try:
            self._serve_connection(conn, attempt)
        except (ssl.SSLError, OSError, ValueError) as exc:
            diag(f"peer attempt {attempt} ended: {type(exc).__name__}: {exc}")
        finally:
            close_quietly(stream)

    def _serve_connection(self, conn, attempt):
        stream = conn.stream
        if self.mode == "sc13":
            self._config_probe(stream, attempt)
            return
        if self.mode == "sc2" and attempt in SC2_DROP_ATTEMPTS:
            head = recv_exact(stream, 8)
            note(f"ATTEMPT {attempt} DROP")
            diag(f"peer attempt {attempt} drop header="
                 f"{head.hex() if head else 'eof'}")
            self._reset(stream)
            return
        if self.mode == "sc12":
            if attempt == 1:
                if not self._sasl_exchange(stream, accept=True):
                    return
            else:
                if not self._sasl_exchange(stream, accept=False):
                    return
                A2.drain_to_eof(stream)
                return
        if not self._handshake(conn, stream):
            return
        SERVERS[self.mode](self, conn, stream, attempt)

    def _config_probe(self, stream, attempt):
        stream.settimeout(1.0)
        try:
            data = stream.recv(8)
        except (ssl.SSLError, socket.timeout, OSError):
            data = b""
        if not data:
            note(f"ATTEMPT {attempt} NO-AMQP")
        else:
            diag(f"peer attempt {attempt} config bytes={data.hex()}")
            note(f"PEER config-bytes {data.hex()}")

    def _sasl_exchange(self, stream, accept):
        head = recv_exact(stream, 8)
        if head != SASL_HEADER:
            diag(f"peer expected SASL header, got "
                 f"{head.hex() if head else 'eof'}")
            return False
        stream.sendall(SASL_HEADER)
        stream.sendall(A2.sasl_frame(A2.sasl_mechanisms_body()))
        received = A2.read_sasl_frame(stream)
        if received is None or received[0] != "sasl-init":
            diag("peer expected sasl-init")
            return False
        _, items = received
        mechanism = A2.text_of(A2.field(items, 1))
        response = A2.field(items, 2)
        response_len = len(response[1]) if response and response[0] == "bin" else 0
        note(f"SASL_INIT {mechanism} len={response_len}")
        if accept:
            stream.sendall(A2.sasl_frame(A2.sasl_outcome_body(0)))
            note("AUTH_ACCEPTED")
        else:
            stream.sendall(A2.sasl_frame(A2.sasl_outcome_body(1)))
            note("AUTH_REFUSED")
        return True

    def _handshake(self, conn, stream):
        head = recv_exact(stream, 8)
        if head != PROTOCOL_HEADER:
            diag(f"peer expected AMQP header, got "
                 f"{head.hex() if head else 'eof'}")
            return False
        note("PROTOCOL ok")
        stream.sendall(PROTOCOL_HEADER)
        opened = conn.read_frame()
        if opened is None or opened["name"] != "open":
            diag("peer expected open")
            return False
        note("OPEN ok")
        stream.sendall(A1.frame(0, A1.open_body("amqp-leanin-s2-peer")))
        begun = conn.read_frame()
        if begun is None or begun["name"] != "begin":
            diag("peer expected begin")
            return False
        note("BEGIN ok")
        stream.sendall(A1.frame(0, A1.begin_body(
            0, SESSION_INCOMING_WINDOW, SESSION_OUTGOING_WINDOW)))
        for _ in range(2):
            attached = conn.read_frame()
            if attached is None or attached["name"] != "attach":
                diag("peer expected attach")
                return False
            fields = attached["fields"]
            name = A1.text_of(A1.field(fields, 1))
            handle = A1.int_of(A1.field(fields, 2))
            role = A1.bool_of(A1.field(fields, 3))
            note(f"ATTACH {name} {handle} {'true' if role else 'false'}")
        stream.sendall(A1.frame(0, A1.attach_body(
            "receive", PEER_SENDER_HANDLE, False, 0)))
        stream.sendall(A1.frame(0, A1.attach_body(
            "send", PEER_RECEIVER_HANDLE, True)))
        stream.sendall(A1.frame(0, A1.flow_body(
            0, SESSION_INCOMING_WINDOW, 0, SESSION_OUTGOING_WINDOW,
            PEER_RECEIVER_HANDLE, 0, LINK_CREDIT)))
        note(f"CREDIT_SENT {SESSION_INCOMING_WINDOW} {LINK_CREDIT}")
        conns = self.counters.connected()
        note(f"CONNECT {conns}")
        return True

    # -- frame polling and reporting --------------------------------------

    def _poll(self, conn, allow_commands=True):
        if allow_commands:
            try:
                return ("command", self.commands.get_nowait())
            except queue.Empty:
                pass
        try:
            if conn.stream.pending() or select.select(
                    [conn.stream], [], [], 0.02)[0]:
                fr = conn.read_frame()
                if fr is None:
                    return ("eof", None)
                return ("frame", fr)
        except (ssl.SSLError, OSError, ValueError):
            return ("eof", None)
        return ("idle", None)

    def _handle_frame(self, conn, fr):
        name = fr["name"]
        if name == "transfer":
            fields = fr["fields"]
            delivery_id = A1.int_of(A1.field(fields, 2))
            tag_field = A1.field(fields, 3)
            tag = tag_field[1] if tag_field and tag_field[0] == "bin" else b""
            message_format = A1.int_of(A1.field(fields, 4))
            try:
                data, others = A1.parse_message_sections(fr["payload"])
            except ValueError as exc:
                diag(f"peer transfer parse error: {exc}")
                return ("bad", None)
            note(f"OUTBOUND {delivery_id} {tag.hex()} {message_format} "
                 f"{data.hex()} {others}")
            key = data.hex()
            with self.transfer_lock:
                self.transfer_counts[key] = self.transfer_counts.get(key, 0) + 1
            return ("transfer", {
                "id": delivery_id, "tag": tag, "format": message_format,
                "data": data, "others": others})
        if name == "disposition":
            fields = fr["fields"]
            role = A1.role_token(A1.field(fields, 1))
            first = A1.int_of(A1.field(fields, 2))
            last = A1.int_of(A1.field(fields, 3))
            settled = A1.bool_token(A1.field(fields, 4))
            state = A1.state_marker(A1.field(fields, 5))
            note(f"DISPOSITION {role} {first} {last} {settled} {state}")
            self.counters.disposition_parsed()
            return ("disposition", {"role": role, "first": first, "last": last,
                                    "settled": settled, "state": state})
        return (name, None)

    def _send_inbound(self, stream, payload, delivery_id):
        tag = delivery_id.to_bytes(4, "big")
        stream.sendall(A1.frame(
            0, A1.transfer_body(
                PEER_SENDER_HANDLE, delivery_id, tag, False),
            A1.data_message(payload)))
        note(f"INBOUND {delivery_id} {tag.hex()} {payload.hex()}")

    def _send_settled_accept(self, stream, first, last):
        items = [A1.enc_bool(True), A1.enc_uint(first), A1.enc_uint(last),
                 A1.enc_bool(True), A1.accepted_state()]
        stream.sendall(A1.frame(0, A1.disposition_body_items(items)))
        role = "receiver"
        settled = "true"
        value, _ = A1.read_value(A1.accepted_state(), 0)
        state = A1.state_marker(value)
        note(f"DISPOSITION_SENT {role} {first} {last} {settled} {state}")

    def _reset(self, stream):
        try:
            stream.setsockopt(
                socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
        except OSError:
            pass
        close_quietly(stream)

    def _send_fault(self, conn, stream):
        stream.sendall(b"\x00\x00\x00\x04")
        note("FAULT_SENT")
        try:
            stream.settimeout(2.0)
            while True:
                fr = conn.read_frame()
                if fr is None:
                    return
        except (ssl.SSLError, OSError, ValueError):
            return

    def _serve_passive(self, conn, stream):
        while True:
            kind, value = self._poll(conn, True)
            if kind == "eof":
                return
            if kind == "idle":
                continue
            if kind == "command":
                if value == "RESET":
                    self._reset(stream)
                    note("RESET_DONE")
                    return
                if value == "FAULT":
                    self._send_fault(conn, stream)
                    return
                continue
            if kind == "frame":
                self._handle_frame(conn, value)

    # -- per-mode session scripts -----------------------------------------

    def serve_sc1(self, conn, stream, attempt):
        if attempt == 2:
            self._send_inbound(stream, b"S2C1:replacement", 0)
        self._serve_passive(conn, stream)

    def serve_sc2(self, conn, stream, attempt):
        if attempt == 7:
            self._send_inbound(stream, b"S2C2:recovered", 0)
        elif attempt == 8:
            self._send_inbound(stream, b"S2C2:recovered-again", 0)
        self._serve_passive(conn, stream)

    def serve_sc3(self, conn, stream, attempt):
        if attempt == 2:
            self._send_inbound(stream, b"S2C3:replacement", 0)
        self._serve_passive(conn, stream)

    def serve_sc4(self, conn, stream, attempt):
        if attempt == 2:
            self._send_inbound(stream, b"S2C4:replacement", 0)
        self._serve_passive(conn, stream)

    def serve_sc5(self, conn, stream, attempt):
        if attempt == 1:
            settled = False
            barrier = False
            while True:
                kind, value = self._poll(conn, True)
                if kind == "eof":
                    return
                if kind == "idle":
                    continue
                if kind == "command":
                    if value == "RESET":
                        self._reset(stream)
                        note("RESET_DONE")
                        return
                    continue
                if kind == "frame":
                    name, parsed = self._handle_frame(conn, value)
                    if name == "transfer" and not settled and parsed is not None:
                        did = parsed["id"]
                        self._send_settled_accept(stream, did, did)
                        settled = True
                        if not barrier:
                            self._send_inbound(stream, b"S2C5:barrier", 0)
                            barrier = True
            return
        if attempt == 2:
            self._send_inbound(stream, b"S2C5:replacement", 0)
        self._serve_passive(conn, stream)

    def serve_sc6(self, conn, stream, attempt):
        if attempt == 1:
            self._send_inbound(stream, b"S2C6:old", 0)
        else:
            self._send_inbound(stream, b"S2C6:new", 0)
        self._serve_passive(conn, stream)

    def serve_sc7(self, conn, stream, attempt):
        if attempt == 2:
            self._send_inbound(stream, b"S2C7:replacement", 0)
        self._serve_passive(conn, stream)

    def serve_sc8(self, conn, stream, attempt):
        if attempt == 1:
            transfers = []
            while len(transfers) < 2:
                kind, value = self._poll(conn, True)
                if kind == "eof":
                    return
                if kind == "idle":
                    continue
                if kind == "command":
                    if value == "RESET":
                        self._reset(stream)
                        note("RESET_DONE")
                        return
                    continue
                if kind == "frame":
                    name, parsed = self._handle_frame(conn, value)
                    if name == "transfer" and parsed is not None:
                        transfers.append(parsed)
            for parsed in transfers:
                did = parsed["id"]
                self._send_settled_accept(stream, did, did)
            self._send_inbound(stream, b"S2C8:barrier1", 0)
            self._serve_passive(conn, stream)
            return
        if attempt == 2:
            transfer = None
            while transfer is None:
                kind, value = self._poll(conn, True)
                if kind == "eof":
                    return
                if kind == "idle":
                    continue
                if kind == "command":
                    if value == "RESET":
                        self._reset(stream)
                        note("RESET_DONE")
                        return
                    continue
                if kind == "frame":
                    name, parsed = self._handle_frame(conn, value)
                    if name == "transfer" and parsed is not None:
                        transfer = parsed
            did = transfer["id"]
            self._send_settled_accept(stream, did, did)
            self._send_inbound(stream, b"S2C8:barrier2", 0)
            self._serve_passive(conn, stream)
            return
        self._serve_passive(conn, stream)

    def serve_sc9(self, conn, stream, attempt):
        self._serve_passive(conn, stream)

    def serve_sc10(self, conn, stream, attempt):
        self._serve_passive(conn, stream)

    def serve_sc11(self, conn, stream, attempt):
        if attempt == 1:
            stream.sendall(A1.frame(
                0, A1.enc_described(CLOSE_DESCRIPTOR, A1.enc_list([]))))
            note("CLEAN_CLOSE_SENT")
            try:
                stream.settimeout(A1.SOCKET_TIMEOUT)
                while True:
                    fr = conn.read_frame()
                    if fr is None:
                        return
            except (ssl.SSLError, OSError, ValueError):
                return
            return
        if attempt == 2:
            self._send_inbound(stream, b"S2C11:replacement", 0)
        self._serve_passive(conn, stream)

    def serve_sc12(self, conn, stream, attempt):
        self._serve_passive(conn, stream)

    def serve_sc13(self, conn, stream, attempt):
        self._config_probe(stream, attempt)


SERVERS = {
    "sc1": Peer.serve_sc1,
    "sc2": Peer.serve_sc2,
    "sc3": Peer.serve_sc3,
    "sc4": Peer.serve_sc4,
    "sc5": Peer.serve_sc5,
    "sc6": Peer.serve_sc6,
    "sc7": Peer.serve_sc7,
    "sc8": Peer.serve_sc8,
    "sc9": Peer.serve_sc9,
    "sc10": Peer.serve_sc10,
    "sc11": Peer.serve_sc11,
    "sc12": Peer.serve_sc12,
    "sc13": Peer.serve_sc13,
}


def main(argv):
    if len(argv) == 2 and argv[1] in SERVERS:
        Peer(argv[1]).run()
        return 0
    diag("peer bad arguments")
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
