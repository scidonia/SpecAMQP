#!/usr/bin/env python3
"""Independent loopback peer for the supervisor contracts.

The interpreted Lean caller owns every assertion. This peer binds a loopback
TLS listener, parses the caller's protocol headers and AMQP or SASL frames, and
reports what it observed, one flushed line per observation. It contains no
assertion, starts no broker, and reaches no network address outside 127.0.0.1.

The AMQP value codec and the SASL frames are the ones the client and auth
contract peers already carry: this file loads those peers by path and uses
their parsers and encoders, so the supervisor contracts do not grow a second
codec. The certificate and key are the fixed PEM set under
``../channel/fixtures/``, read-only.

The peer keeps one listener for the whole run and serves every connection on
it. Each accepted TLS connection is one *attempt*; a completed AMQP handshake
is one *parsed connection*. Reports:

  READY <port>
  ATTEMPT <n> DROP <detail>            told to expect a transient failure
  ATTEMPT <n> TLS-FAIL <type>          TLS establishment failed
  ATTEMPT <n> NO-AMQP                 TLS established, no AMQP/SASL header
  PROTOCOL ok
  OPEN ok | BEGIN ok | ATTACH <name> <handle> <role>
  CREDIT_SENT <incoming-window> <link-credit>
  CONNECT <n>                         nth parsed AMQP session
  INBOUND <data-hex>                  a message the peer sent
  OUTBOUND <delivery-id> <tag-hex> <message-format> <data-hex> <other-sections>
  DISPOSITION_SENT <role> <first> <last> <settled>
  FILL_READY <count>
  CLEAN_CLOSE_SENT
  CLOSE_RECEIVED
  SASL_INIT <name> <mechanism> len=<octets>
  AUTH_REFUSED
  TLS_CLOSED <n>
  REOPEN_SENT <handle> <next-incoming-id> <incoming-window> <next-outgoing-id> \
              <outgoing-window> <delivery-count> <link-credit>
  STATS conns=<n> attempts=<n>
  WAIT observed=<conn|event|timeout> conns=<n> attempts=<n>
  TRANSFER_COUNT <data-hex> <n>       parsed Transfers carrying that payload,
                                      across every connection of the run
  RESET_DONE
  TEARDOWN eof
  CONNECTION <n> PEER error:<Type>
  PEER unknown-command <line>

Commands read from standard input, one per line:

  FILL <n>                 first session: send n distinct inbound deliveries,
                           then wait for n settled dispositions and report
                           FILL_READY n
  RESET                    first session: send a real TCP reset, then
                           RESET_DONE, and leave the listener open
  REOPEN                   first session: reopen the peer's session window and
                           send one inbound barrier
  PROBE                    report the current counters
  WAIT <attempts> <conns> <ms>
                           wait until an attempt or a parsed connection beyond
                           the supplied baseline appears, or ms elapses, and
                           report the counters
  COUNT <data-hex>         report how many parsed Transfers carried exactly
                           that Data payload, across every connection

Modes, selected by the first argument:

  s2-c1    one session, then a real reset on RESET; the replacement session
           completes and sends S2:C1:response
  s2-c1a   one session with FILL/RESET; the replacement session sends
           S2:C1a:replacement
  s2-c1b   one session, then a clean AMQP Close; any later connection is a
           parsed replacement
  s2-c2a   one session and a reset; the next five attempts are dropped after
           their protocol header, and the sixth replacement completes and
           sends S2:C2a:recovered
  s2-c2b   the static synthetic PLAIN pair is accepted on the first session
           and on any attempt after the first replacement; the first
           replacement is refused with the auth outcome
  s2-c2c   the launch environment carries one policy variable, so the first
           TLS session carries no AMQP bytes and is reported as TLS_CLOSED;
           a later connection completes the AMQP handshake
  s2-c2d   one session whose peer session window is exhausted; REOPEN reopens
           it and sends a barrier; later Transfers are reported
  s2-c2e   one session and a reset; any later connection is parsed
  s2-c3    one session, then a reset on RESET; the replacement completes and
           sends S2:C3:replacement, and its parsed Transfers are reported
  s2-c3-staged
           s2-c3, except that the replacement handshake reads and reports only
           the one outgoing Attach a suppressed sender-link write leaves, then
           sends both peer Attach replies and credit without waiting for the
           sender Attach. It is selected only for the reconstruction red.
  s2-c4    the first outgoing Transfer is parsed and reported, answered with a
           settled receiver Disposition and one inbound barrier; RESET then
           sends a real reset; the replacement sends S2:C4:replacement, and
           every parsed Transfer is counted per payload across connections

No timeout here is an assertion. Socket and accept timeouts bound liveness, so
a peer that cannot complete its part reports a setup event instead of hanging
the caller.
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


# The A1 client peer owns the AMQP codec and the A2 auth peer owns the SASL
# frames; both are read-only contract files for their own packages.
A1 = _load("s2_client_peer_codec", _HERE.parent / "client" / "peer.py")
A2 = _load("s2_auth_peer_codec", _HERE.parent / "auth" / "peer.py")

note = A1.note
PROTOCOL_HEADER = A1.PROTOCOL_HEADER
SASL_HEADER = A2.SASL_HEADER
CLOSE_DESCRIPTOR = 0x18

PEER_SENDER_HANDLE = 30
PEER_RECEIVER_HANDLE = 20
SESSION_INCOMING_WINDOW = 64
SESSION_OUTGOING_WINDOW = 64
LINK_CREDIT = 8

C1_RESPONSE = b"S2:C1:response"
C1A_FILL_PREFIX = "S2:C1a:fill-"
C1A_REPLACEMENT = b"S2:C1a:replacement"
C2A_RECOVERED = b"S2:C2a:recovered"
C2B_THIRD = b"S2:C2b:third"
C2C_THIRD = b"S2:C2c:third"
C2D_BARRIER = b"S2:C2d:barrier"
C3_REPLACEMENT = b"S2:C3:replacement"
C4_BARRIER = b"S2:C4:barrier"
C4_REPLACEMENT = b"S2:C4:replacement"

# s2-c2a drops this many replacement attempts after their protocol header, so
# the next accepted attempt is the one that completes the handshake.
C2A_DROP_ATTEMPTS = range(2, 7)


class Counters:
    """The parsed-connection and attempt counters, under one lock so a WAIT and
    an accepted connection cannot disagree about what has been observed."""

    def __init__(self):
        self.cond = threading.Condition()
        self.conns = 0
        self.attempts = 0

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

    def snapshot(self):
        with self.cond:
            return self.conns, self.attempts

    def wait_beyond(self, attempts, conns, timeout_s):
        deadline = time.monotonic() + timeout_s
        with self.cond:
            while True:
                if self.attempts > attempts or self.conns > conns:
                    return self.conns, self.attempts
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    return self.conns, self.attempts
                self.cond.wait(remaining)


class Peer:
    def __init__(self, mode, cert_file, key_file):
        self.mode = mode
        self.counters = Counters()
        self.first_queue = queue.Queue()
        self.dispatch_queue = queue.Queue()
        self.transfer_lock = threading.Lock()
        self.transfer_counts = {}
        self.context = A1.server_context(cert_file, key_file)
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
            elif name == "FILL" and len(parts) == 2:
                self.first_queue.put(("FILL", parts[1]))
            elif name in ("RESET", "REOPEN"):
                self.first_queue.put((name, None))
            else:
                note(f"PEER unknown-command {line.strip()}")

    def _dispatch_loop(self):
        while True:
            command = self.dispatch_queue.get()
            if command is None:
                return
            name, payload = command
            if name == "PROBE":
                conns, attempts = self.counters.snapshot()
                note(f"STATS conns={conns} attempts={attempts}")
            elif name == "WAIT":
                from_attempts, from_conns, millis = payload
                self.counters.wait_beyond(
                    from_attempts, from_conns, millis / 1000.0)
                conns, attempts = self.counters.snapshot()
                observed = ("event"
                            if attempts > from_attempts or conns > from_conns
                            else "timeout")
                note(f"WAIT observed={observed} conns={conns} "
                     f"attempts={attempts}")
            elif name == "COUNT":
                with self.transfer_lock:
                    count = self.transfer_counts.get(payload, 0)
                note(f"TRANSFER_COUNT {payload} {count}")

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

    # -- connection handling ----------------------------------------------

    def _handle(self, conn, attempt):
        try:
            conn.settimeout(A1.SOCKET_TIMEOUT)
            stream = self.context.wrap_socket(conn, server_side=True)
        except Exception as exc:  # noqa: BLE001 - reported, not asserted
            note(f"ATTEMPT {attempt} TLS-FAIL {type(exc).__name__}")
            self._close_quietly(conn)
            return
        try:
            if self.mode == "s2-c2a" and attempt in C2A_DROP_ATTEMPTS:
                self._drop(stream, attempt)
                return
            if self.mode == "s2-c2b":
                if attempt == 2:
                    self._sasl_refusal(stream, attempt)
                    return
                if not self._sasl_accept(stream):
                    return
            if self.mode == "s2-c2c" and attempt == 1:
                self._config_refusal(stream, attempt)
                return
            incoming_window = (0 if self.mode == "s2-c2d" and attempt == 1
                               else SESSION_INCOMING_WINDOW)
            attaches = (1 if self.mode == "s2-c3-staged" and attempt != 1
                        else 2)
            if not self._handshake(stream, attempt, incoming_window, attaches):
                return
            SERVERS[self.mode](self, stream, attempt)
        except (ssl.SSLError, OSError, ValueError) as exc:
            note(f"CONNECTION {attempt} PEER error:{type(exc).__name__}")
        finally:
            self._close_quietly(stream)

    def _handshake(self, stream, attempt, incoming_window, expects_attaches=2):
        head = A1.recv_exact(stream, 8)
        if head != PROTOCOL_HEADER:
            note(f"ATTEMPT {attempt} PROTOCOL-FAIL "
                 f"got={head.hex() if head else 'eof'}")
            return False
        note("PROTOCOL ok")
        stream.sendall(PROTOCOL_HEADER)
        opened = A1.read_frame(stream)
        if opened is None or opened[2] != "open":
            note("OPEN fail")
            return False
        note("OPEN ok")
        stream.sendall(A1.frame(0, A1.open_body("amqp-leanin-s2-peer")))
        begun = A1.read_frame(stream)
        if begun is None or begun[2] != "begin":
            note("BEGIN fail")
            return False
        note("BEGIN ok")
        stream.sendall(A1.frame(0, A1.begin_body(
            0, SESSION_INCOMING_WINDOW, SESSION_OUTGOING_WINDOW)))
        for _ in range(expects_attaches):
            attached = A1.read_frame(stream)
            if attached is None or attached[2] != "attach":
                note("ATTACH fail")
                return False
            fields = attached[3]
            note(f"ATTACH {A1.text_of(A1.field(fields, 1))} "
                 f"{A1.int_of(A1.field(fields, 2))} "
                 f"{A1.bool_of(A1.field(fields, 3))}")
        stream.sendall(A1.frame(
            0, A1.attach_body("receive", PEER_SENDER_HANDLE, False, 0)))
        stream.sendall(A1.frame(
            0, A1.attach_body("send", PEER_RECEIVER_HANDLE, True)))
        stream.sendall(A1.frame(0, A1.flow_body(
            0, incoming_window, 0, SESSION_OUTGOING_WINDOW,
            PEER_RECEIVER_HANDLE, 0, LINK_CREDIT)))
        note(f"CREDIT_SENT {incoming_window} {LINK_CREDIT}")
        parsed = self.counters.connected()
        note(f"CONNECT {parsed}")
        return True

    def _drop(self, stream, attempt):
        head = A1.recv_exact(stream, 8)
        note(f"ATTEMPT {attempt} DROP "
             f"header={head.hex() if head else 'eof'}")
        self._reset(stream)

    def _sasl_accept(self, stream):
        """The acceptance half of the static PLAIN exchange: the caller is
        started with both synthetic policy variables, so its first connection
        selects PLAIN. The peer parses the header, mechanisms, and
        initial-response, then answers with a successful outcome and lets the
        AMQP handshake follow."""
        head = A1.recv_exact(stream, 8)
        if head != SASL_HEADER:
            note(f"ATTEMPT 1 SASL-EXPECTED "
                 f"got={head.hex() if head else 'eof'}")
            return False
        note("SASL header")
        stream.sendall(SASL_HEADER)
        stream.sendall(A2.sasl_frame(A2.sasl_mechanisms_body()))
        received = A2.read_sasl_frame(stream)
        if received is None:
            note("SASL_INIT none")
            return False
        name, items = received
        mechanism = A2.text_of(A2.field(items, 1))
        response = A2.field(items, 2)
        response_len = len(response[1]) if response[0] == "bin" else 0
        note(f"SASL_INIT {name} {mechanism} len={response_len}")
        stream.sendall(A2.sasl_frame(A2.sasl_outcome_body(0)))
        note("AUTH_ACCEPTED")
        return True

    def _sasl_refusal(self, stream, attempt):
        head = A1.recv_exact(stream, 8)
        if head != SASL_HEADER:
            note(f"ATTEMPT {attempt} SASL-EXPECTED "
                 f"got={head.hex() if head else 'eof'}")
            return
        note("SASL header")
        stream.sendall(SASL_HEADER)
        stream.sendall(A2.sasl_frame(A2.sasl_mechanisms_body()))
        received = A2.read_sasl_frame(stream)
        if received is None:
            note("SASL_INIT none")
            return
        name, items = received
        mechanism = A2.text_of(A2.field(items, 1))
        response = A2.field(items, 2)
        response_len = len(response[1]) if response[0] == "bin" else 0
        note(f"SASL_INIT {name} {mechanism} len={response_len}")
        stream.sendall(A2.sasl_frame(A2.sasl_outcome_body(1)))
        note("AUTH_REFUSED")
        A1.drain_to_eof(stream)

    def _config_refusal(self, stream, attempt):
        stream.settimeout(A1.SOCKET_TIMEOUT)
        try:
            head = A1.recv_exact(stream, 8)
        except (ssl.SSLError, OSError):
            head = None
        if head is None:
            note(f"ATTEMPT {attempt} NO-AMQP")
        else:
            note(f"ATTEMPT {attempt} UNEXPECTED-header {head.hex()}")
        note(f"TLS_CLOSED {attempt}")

    # -- frame and command polling ----------------------------------------

    def _poll(self, stream, use_first_commands):
        """One event: a queued first-session command, a parsed frame, end of
        stream, or nothing. Commands are checked before the socket so a reset
        the caller asked for is never overtaken by an unrelated frame."""
        if use_first_commands:
            try:
                command = self.first_queue.get_nowait()
                return ("command", command)
            except queue.Empty:
                pass
        try:
            if stream.pending() or select.select([stream], [], [], 0.02)[0]:
                received = A1.read_frame(stream)
                if received is None:
                    return ("eof", None)
                return ("frame", received)
        except (ssl.SSLError, OSError, ValueError):
            return ("eof", None)
        return ("idle", None)

    def _send_inbound(self, stream, payload, delivery_id):
        tag = delivery_id.to_bytes(4, "big")
        stream.sendall(A1.frame(
            0, A1.transfer_body(PEER_SENDER_HANDLE, delivery_id, tag, False),
            A1.data_message(payload)))
        note(f"INBOUND {payload.hex()}")

    def _reset(self, stream):
        try:
            stream.setsockopt(
                socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
        except OSError:
            pass
        self._close_quietly(stream)

    @staticmethod
    def _close_quietly(stream):
        try:
            stream.close()
        except OSError:
            pass

    # -- per-mode session scripts -----------------------------------------

    def _c1_serve(self, stream, attempt):
        if attempt == 1:
            while True:
                kind, value = self._poll(stream, True)
                if kind == "eof":
                    return
                if kind == "command" and value[0] == "RESET":
                    self._reset(stream)
                    note("RESET_DONE")
                    return
            return
        self._send_inbound(stream, C1_RESPONSE, 0)
        while True:
            kind, value = self._poll(stream, False)
            if kind == "eof":
                return
            if kind == "frame" and value[2] == "transfer":
                A1.report_transfer(value)

    def _c1a_serve(self, stream, attempt):
        if attempt != 1:
            self._send_inbound(stream, C1A_REPLACEMENT, 0)
            while True:
                kind, value = self._poll(stream, False)
                if kind == "eof":
                    return
            return
        while True:
            kind, value = self._poll(stream, True)
            if kind == "eof":
                return
            if kind != "command":
                continue
            if value[0] == "RESET":
                self._reset(stream)
                note("RESET_DONE")
                return
            if value[0] != "FILL":
                continue
            count = int(value[1])
            for index in range(count):
                payload = f"{C1A_FILL_PREFIX}{index}".encode()
                self._send_inbound(stream, payload, index)
            settled = 0
            while settled < count:
                inner_kind, inner = self._poll(stream, True)
                if inner_kind == "eof":
                    return
                if inner_kind == "command" and inner[0] == "RESET":
                    self._reset(stream)
                    note("RESET_DONE")
                    return
                if inner_kind == "frame" and inner[2] == "disposition":
                    note(f"DISPOSITION_SENT {A1.disposition_text(inner[3])}")
                    settled += 1
            note(f"FILL_READY {count}")

    def _c1b_serve(self, stream, attempt):
        if attempt != 1:
            while True:
                kind, value = self._poll(stream, False)
                if kind == "eof":
                    return
            return
        stream.sendall(A1.frame(
            0, A1.enc_described(CLOSE_DESCRIPTOR, A1.enc_list([]))))
        note("CLEAN_CLOSE_SENT")
        while True:
            kind, value = self._poll(stream, False)
            if kind == "eof":
                return
            if kind == "frame" and value[2] == "close":
                note("CLOSE_RECEIVED")
                return

    def _c2a_serve(self, stream, attempt):
        if attempt == 1:
            while True:
                kind, value = self._poll(stream, True)
                if kind == "eof":
                    return
                if kind == "command" and value[0] == "RESET":
                    self._reset(stream)
                    note("RESET_DONE")
                    return
            return
        self._send_inbound(stream, C2A_RECOVERED, 0)
        while True:
            kind, value = self._poll(stream, False)
            if kind == "eof":
                return

    def _c2d_serve(self, stream, attempt):
        if attempt != 1:
            while True:
                kind, value = self._poll(stream, False)
                if kind == "eof":
                    return
            return
        while True:
            kind, value = self._poll(stream, True)
            if kind == "eof":
                return
            if kind == "command" and value[0] == "REOPEN":
                stream.sendall(A1.frame(
                    0, A1.flow_body(0, 1, 0, SESSION_OUTGOING_WINDOW,
                                    PEER_RECEIVER_HANDLE, 0, LINK_CREDIT)))
                note(f"REOPEN_SENT {PEER_RECEIVER_HANDLE} 0 1 0 "
                     f"{SESSION_OUTGOING_WINDOW} 0 {LINK_CREDIT}")
                self._send_inbound(stream, C2D_BARRIER, 0)
            elif kind == "frame" and value[2] == "transfer":
                A1.report_transfer(value)

    def _c2e_serve(self, stream, attempt):
        if attempt != 1:
            while True:
                kind, value = self._poll(stream, False)
                if kind == "eof":
                    return
            return
        while True:
            kind, value = self._poll(stream, True)
            if kind == "eof":
                return
            if kind == "command" and value[0] == "RESET":
                self._reset(stream)
                note("RESET_DONE")
                return

    def _c3_serve(self, stream, attempt):
        if attempt == 1:
            while True:
                kind, value = self._poll(stream, True)
                if kind == "eof":
                    return
                if kind == "command" and value[0] == "RESET":
                    self._reset(stream)
                    note("RESET_DONE")
                    return
            return
        self._send_inbound(stream, C3_REPLACEMENT, 0)
        while True:
            kind, value = self._poll(stream, False)
            if kind == "eof":
                return
            if kind == "frame" and value[2] == "transfer":
                A1.report_transfer(value)

    def _count_transfer(self, received):
        parsed = A1.report_transfer(received)
        if parsed is None:
            return None
        data = parsed[2]
        key = data.hex()
        with self.transfer_lock:
            self.transfer_counts[key] = self.transfer_counts.get(key, 0) + 1
        return parsed

    def _c4_serve(self, stream, attempt):
        if attempt == 1:
            settled = False
            while True:
                kind, value = self._poll(stream, True)
                if kind == "eof":
                    return
                if kind == "command" and value[0] == "RESET":
                    self._reset(stream)
                    note("RESET_DONE")
                    return
                if (not settled and kind == "frame"
                        and value[2] == "transfer"):
                    parsed = self._count_transfer(value)
                    if parsed is None:
                        continue
                    delivery_id = parsed[0]
                    A1.send_outcome_disposition(
                        stream, delivery_id, delivery_id, True,
                        A1.accepted_state(), "accepted")
                    self._send_inbound(stream, C4_BARRIER, 0)
                    settled = True
            return
        self._send_inbound(stream, C4_REPLACEMENT, 0)
        while True:
            kind, value = self._poll(stream, False)
            if kind == "eof":
                return
            if kind == "frame" and value[2] == "transfer":
                self._count_transfer(value)

    def _c2b_serve(self, stream, attempt):
        if attempt == 1:
            self._c2e_serve(stream, attempt)
            return
        self._send_inbound(stream, C2B_THIRD, 0)
        while True:
            kind, value = self._poll(stream, False)
            if kind == "eof":
                return

    def _c2c_serve(self, stream, attempt):
        if attempt == 1:
            self._c2e_serve(stream, attempt)
            return
        self._send_inbound(stream, C2C_THIRD, 0)
        while True:
            kind, value = self._poll(stream, False)
            if kind == "eof":
                return


SERVERS = {
    "s2-c1": Peer._c1_serve,
    "s2-c1a": Peer._c1a_serve,
    "s2-c1b": Peer._c1b_serve,
    "s2-c2a": Peer._c2a_serve,
    "s2-c2b": Peer._c2b_serve,
    "s2-c2c": Peer._c2c_serve,
    "s2-c2d": Peer._c2d_serve,
    "s2-c2e": Peer._c2e_serve,
    "s2-c3": Peer._c3_serve,
    "s2-c3-staged": Peer._c3_serve,
    "s2-c4": Peer._c4_serve,
}


def main(argv):
    if len(argv) == 4 and argv[1] in SERVERS:
        Peer(argv[1], argv[2], argv[3]).run()
        return 0
    note("PEER error=bad arguments")
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
