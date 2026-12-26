#!/usr/bin/env python3
"""Independent loopback peer for the AmqpLeanIn service contracts.

The compiled Lean caller owns every assertion. This peer binds one loopback TLS
listener on 127.0.0.1 port 0, parses the caller's protocol headers and AMQP
frames, and reports what it observed as one flushed line per event. It contains
no assertion and no outcome timer; socket timeouts only bound liveness so a peer
that cannot complete its part reports an event instead of hanging the caller.

The AMQP value codec and frame helpers are loaded from the client contract peer
by path and reused read-only. The fixed PEM fixtures under ../channel/fixtures/
are read-only.

Reports:

  READY <port>
  ATTACH <name> <handle> <role>     client Attach in arrival order;
                                    role false = sender, true = receiver
  CONNECT <n>                       nth parsed AMQP session
  INBOUND <delivery-id> <tag-hex> <payload-hex> [conn=<n>]
  OUTBOUND <delivery-id> <tag-hex> <message-format> <data-hex> <other-sections>
  DISPOSITION_SENT role=<role> first=<first> last=<last> settled=<settled> state=<state> [conn=<n>]
                                    a Disposition the peer wrote to the caller
  BARRIER <index> count=<n> entries=<entry|entry|...>
                                    in sv7 the caller's receiver dispositions
                                    parsed before the indexed barrier Transfer,
                                    each entry role:first:last:settled:state or -
  FLOW_SENT <handle> <delivery-count> <link-credit> <drain> [conn=<n>]
                                    a client Flow; drain is true, false, or -
  P1_DISPOSITION role=<role> first=<first> last=<last> settled=<settled> state=<state> [conn=<n>]
                                    a client Disposition; state is accepted,
                                    released, rejected, or the canonical marker;
                                    a rejected state additionally appends
                                    rejected_fields=<n|-> error_fields=<n|->
                                    error_condition=<sym|-> error_description=<str|->
                                    info=<absent|present>
  CLOSE_RECEIVED conn=<n> dispositions=<n> flows=<n>
                                    the per-connection counts when a client Close
                                    is parsed; conn is its CONNECT number
  P1_EOF conn=<n> close=<true|false> tls=<clean|ragged|timeout|error>
                                    in sv9 and sv10, when the TLS stream ends:
                                    whether the client's AMQP Close was parsed
                                    before the end and how the TLS session ended
                                    (clean = close_notify, ragged = EOF without
                                    close_notify); other modes omit this line
  SYNCED conn=<n> dispositions=<n> flows=<n>
                                    the per-connection counts after draining
                                    already-flushed frames, in reply to SYNC
  RESET_DONE conn=<n> dispositions=<n> flows=<n>
                                    the per-connection counts when RESET drops
                                    the active connection; conn is its CONNECT
                                    number
  STATS attempts=<n> conns=<n> dispositions=<n> flows=<n>
                                    the run totals in reply to PROBE

In the tagged session modes sv2, sv3, sv4, sv5, sv6, sv7, sv8, sv9, and sv10
every per-connection report carries ` conn=<n>`, and ATTACH lines carry the
same suffix; the other modes keep the untagged report forms above. In sv7 each
parsed client Transfer is reported as OUTBOUND, settled accepted as
DISPOSITION_SENT, and followed by the BARRIER snapshot of receiver
dispositions parsed before that barrier.

Commands read from standard input, one per line:

  SEND <delivery-id> <payload-hex>
                                    write one unsettled inbound delivery on the
                                    session and report INBOUND
  SEND <session> <payload-hex>      in sv1, sv12, sv2, sv3, sv4, sv5, sv6,
                                    sv7, sv8, sv9, and sv10 write one unsettled
                                    inbound delivery on that session with the
                                    next assigned delivery id
  PROBE                             report the current counters as STATS
  SYNC <session>                    in sv2, sv3, sv4, sv5, sv6, sv7, sv8,
                                    sv9, and sv10 parse every frame already
                                    flushed to that session and report
                                    per-connection counts as SYNCED
  RESET                             drop the active connection and report
                                    RESET_DONE with its parsed counts

Modes, selected by the first argument:

  sv13    one session for the receiver credit window replenishment scenario
  sv13b   sequential sessions for a positive-control receiver and the receiver
          credit window bound scenario
  sv11    sequential sessions for the supervisor drainReceiver retention
          scenario; RESET drops the first session so the caller reconnects
  sv1     sequential sessions for the multi-source serving scenario; the
          single listener maps session 1 to source A and session 2 to source B
  sv12    one session for the prepare-hook scenario; a parsed outbound
          Transfer is settled with an accepted disposition and the session
          serves inbound deliveries requested by session number
  sv2     two tagged sessions for the host-wide concurrency bound scenario;
          session 1 maps to source A and session 2 to source B
  sv3     one tagged session for the host receiver credit window scenario
  sv4     two tagged sessions for the per-link ordering and cross-link
          parallelism scenario; session 1 maps to source A and session 2 to
          source B
  sv5     one tagged session for the handler release-decision scenario
  sv6     one tagged session for the handler reject-with-error and fault
          scenario
  sv7     one tagged session for the deferred-settlement handoff scenario;
          every parsed outbound Transfer is settled accepted and reported with
          a BARRIER snapshot of the caller's receiver dispositions parsed
          before that barrier
  sv8     one tagged session for the drain stop-credit and settle scenario
  sv9     one tagged session for the drain deadline expiry scenario; after a
          parsed AMQP Close the peer reads the TLS shutdown and reports P1_EOF
  sv10    one tagged session for the close state machine scenario; after a
          parsed AMQP Close the peer reads the TLS shutdown and reports P1_EOF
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

_HERE = pathlib.Path(__file__).resolve().parent


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# The client peer owns the AMQP codec and frame helpers; it is a read-only
# contract file for its own package.
A1 = _load("service_client_peer_codec", _HERE.parent / "client" / "peer.py")

CERT_FILE = _HERE.parent / "channel" / "fixtures" / "trusted-leaf.pem"
KEY_FILE = _HERE.parent / "channel" / "fixtures" / "trusted-leaf-key.pem"

PEER_SENDER_HANDLE = A1.PEER_SENDER_HANDLE
PEER_RECEIVER_HANDLE = A1.PEER_RECEIVER_HANDLE
PEER_SENDER_INITIAL_DELIVERY_COUNT = A1.SENDER_INITIAL_DELIVERY_COUNT
SESSION_INCOMING_WINDOW = A1.PEER_SESSION_INCOMING_WINDOW
SESSION_OUTGOING_WINDOW = A1.PEER_SESSION_OUTGOING_WINDOW
PEER_SENDER_CREDIT = 8
ERROR_DESCRIPTOR = 0x1D

SESSION_MODES = ("sv1", "sv12", "sv2", "sv3", "sv4", "sv5", "sv6", "sv7",
                 "sv8", "sv9", "sv10")
TAGGED_MODES = ("sv2", "sv3", "sv4", "sv5", "sv6", "sv7",
                "sv8", "sv9", "sv10")
TERMINAL_MODES = ("sv9", "sv10")

_note_lock = threading.Lock()


def note(line):
    with _note_lock:
        print(line, flush=True)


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


def state_word(value):
    if value is None or value[0] == "null":
        return "-"
    if value[0] == "described":
        code = A1.int_of(value[1])
        if code == A1.ACCEPTED_OUTCOME_CODE:
            return "accepted"
        if code == A1.RELEASED_OUTCOME_CODE:
            return "released"
        if code == A1.REJECTED_OUTCOME_CODE:
            return "rejected"
    return A1.state_marker(value)


def rejected_fields_text(value):
    """Return the trailing rejected-state tokens, or empty for other states."""
    if value is None or value[0] != "described":
        return ""
    if A1.int_of(value[1]) != A1.REJECTED_OUTCOME_CODE:
        return ""
    body = value[2]
    fields = body[1] if body[0] == "list" else []
    rejected_fields = len(fields)
    error = A1.field(fields, 1)
    if error is None or error[0] == "null":
        return (f" rejected_fields={rejected_fields} error_fields=- "
                f"error_condition=- error_description=- info=absent")
    if error[0] == "described" and A1.int_of(error[1]) == ERROR_DESCRIPTOR:
        error_body = error[2]
        error_fields = error_body[1] if error_body[0] == "list" else []
        condition_value = A1.field(error_fields, 1)
        description_value = A1.field(error_fields, 2)
        condition = (f"sym:{condition_value[1]}"
                     if condition_value and condition_value[0] == "sym"
                     else "-")
        description = (f"str:{description_value[1]}"
                       if description_value and description_value[0] == "str"
                       else "-")
        info_value = A1.field(error_fields, 3)
        info = ("present"
                if info_value is not None and info_value[0] != "null"
                else "absent")
        return (f" rejected_fields={rejected_fields} "
                f"error_fields={len(error_fields)} "
                f"error_condition={condition} "
                f"error_description={description} info={info}")
    return (f" rejected_fields={rejected_fields} error_fields=- "
            f"error_condition=- error_description=- info=absent")


class Counters:
    def __init__(self):
        self.lock = threading.Lock()
        self.attempts = 0
        self.conns = 0
        self.dispositions = 0
        self.flows = 0

    def next_attempt(self):
        with self.lock:
            self.attempts += 1
            return self.attempts

    def connected(self):
        with self.lock:
            self.conns += 1
            return self.conns

    def flow_parsed(self):
        with self.lock:
            self.flows += 1

    def disposition_parsed(self):
        with self.lock:
            self.dispositions += 1

    def snapshot(self):
        with self.lock:
            return (self.attempts, self.conns, self.dispositions, self.flows)


class ConnCounters:
    def __init__(self, counters):
        self._counters = counters
        self.dispositions = 0
        self.flows = 0

    def flow_parsed(self):
        self.flows += 1
        self._counters.flow_parsed()

    def disposition_parsed(self):
        self.dispositions += 1
        self._counters.disposition_parsed()

    def snapshot(self):
        return (self.dispositions, self.flows)


class Peer:
    def __init__(self, mode):
        self.mode = mode
        self.tagged = mode in TAGGED_MODES
        self.counters = Counters()
        self.commands = queue.Queue()
        self.session_lock = threading.Lock()
        self.session_commands = {}
        self.session_next_ids = {}
        self.context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        self.context.load_cert_chain(str(CERT_FILE), str(KEY_FILE))
        self.context.minimum_version = ssl.TLSVersion.TLSv1_2
        self.listener, self.port = A1.listen_v4()

    # -- process lifecycle -------------------------------------------------

    def run(self):
        note(f"READY {self.port}")
        threading.Thread(target=self._stdin_loop, daemon=True).start()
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
            session_modes = SESSION_MODES
            if name == "SEND" and len(parts) == 3:
                if self.mode in session_modes:
                    try:
                        session = int(parts[1])
                        payload = bytes.fromhex(parts[2])
                    except ValueError:
                        note(f"ERROR malformed SEND {line.strip()}")
                        continue
                    self._route_session_send(session, payload)
                    continue
                try:
                    delivery_id = int(parts[1])
                    payload = bytes.fromhex(parts[2])
                except ValueError:
                    note(f"ERROR malformed SEND {line.strip()}")
                    continue
                self.commands.put(("SEND", (delivery_id, payload)))
            elif name == "PROBE" and len(parts) == 1:
                if self.mode in session_modes:
                    attempts, conns, dispositions, flows = \
                        self.counters.snapshot()
                    note(f"STATS attempts={attempts} conns={conns} "
                         f"dispositions={dispositions} flows={flows}")
                else:
                    self.commands.put(("PROBE", None))
            elif name == "SYNC" and len(parts) == 2 and self.tagged:
                try:
                    session = int(parts[1])
                except ValueError:
                    note(f"ERROR malformed SYNC {line.strip()}")
                    continue
                self._route_session_command(session, ("SYNC", None))
            elif name == "RESET" and len(parts) == 1:
                self.commands.put(("RESET", None))
            else:
                note(f"ERROR unknown command {line.strip()}")

    def _route_session_send(self, session, payload):
        with self.session_lock:
            commands = self.session_commands.get(session)
            if commands is None:
                note(f"ERROR session {session} is not connected")
                return
            delivery_id = self.session_next_ids.get(session, 0)
            self.session_next_ids[session] = delivery_id + 1
        commands.put(("SEND", (delivery_id, payload)))

    def _route_session_command(self, session, command):
        with self.session_lock:
            commands = self.session_commands.get(session)
        if commands is None:
            note(f"ERROR session {session} is not connected")
            return
        commands.put(command)

    def _accept_loop(self):
        self.listener.settimeout(0.2)
        while True:
            try:
                sock, _ = self.listener.accept()
            except socket.timeout:
                continue
            except OSError:
                return
            attempt = self.counters.next_attempt()
            threading.Thread(target=self._handle,
                             args=(sock, attempt), daemon=True).start()

    # -- connection lifecycle ---------------------------------------------

    def _handle(self, sock, attempt):
        try:
            sock.settimeout(A1.SOCKET_TIMEOUT)
            stream = self.context.wrap_socket(
                sock, server_side=True, suppress_ragged_eofs=False)
        except Exception as exc:  # noqa: BLE001 - reported, not asserted
            note(f"ERROR attempt {attempt} TLS {type(exc).__name__}")
            close_quietly(sock)
            return
        conn = A1.Conn(stream)
        conn.receiver_dispositions = []
        conn.barrier_index = 0
        try:
            conn_id = self._handshake(conn)
            if conn_id is None:
                return
            self._serve(conn, conn_id, ConnCounters(self.counters))
        except (ssl.SSLError, OSError, ValueError) as exc:
            note(f"ERROR attempt {attempt} {type(exc).__name__}: {exc}")
        finally:
            close_quietly(stream)

    def _handshake(self, conn):
        stream = conn.stream
        head = recv_exact(stream, 8)
        if head != A1.AMQP_HEADER:
            note(f"ERROR protocol header differs: "
                 f"{head.hex() if head else 'eof'}")
            return None
        stream.sendall(A1.AMQP_HEADER)
        opened = conn.read_frame()
        if opened is None or opened["name"] != "open":
            note("ERROR open not received")
            return None
        stream.sendall(A1.frame(0, A1.open_body("amqp-leanin-service-peer")))
        begun = conn.read_frame()
        if begun is None or begun["name"] != "begin":
            note("ERROR begin not received")
            return None
        stream.sendall(A1.frame(0, A1.begin_body(
            0, SESSION_INCOMING_WINDOW, SESSION_OUTGOING_WINDOW)))
        tagged = self.tagged
        conns = self.counters.connected() if tagged else None
        suffix = f" conn={conns}" if tagged else ""
        for _ in range(2):
            attached = conn.read_frame()
            if attached is None or attached["name"] != "attach":
                note("ERROR attach not received")
                return None
            fields = attached["fields"]
            name = A1.text_of(A1.field(fields, 1))
            handle = A1.int_of(A1.field(fields, 2))
            role = A1.bool_of(A1.field(fields, 3))
            note(f"ATTACH {name} {handle} {'true' if role else 'false'}{suffix}")
        stream.sendall(A1.frame(0, A1.attach_body(
            "receive", PEER_SENDER_HANDLE, False,
            PEER_SENDER_INITIAL_DELIVERY_COUNT)))
        stream.sendall(A1.frame(0, A1.attach_body(
            "send", PEER_RECEIVER_HANDLE, True)))
        stream.sendall(A1.frame(0, A1.flow_body(
            0, SESSION_INCOMING_WINDOW, 0, SESSION_OUTGOING_WINDOW,
            PEER_RECEIVER_HANDLE, 0, PEER_SENDER_CREDIT)))
        if not tagged:
            conns = self.counters.connected()
        if self.mode in SESSION_MODES:
            with self.session_lock:
                self.session_commands[conns] = queue.Queue()
                self.session_next_ids[conns] = 0
        note(f"CONNECT {conns}")
        return conns

    # -- commands, frames, and reports ------------------------------------

    def _poll(self, conn, conn_id=None):
        commands = self.commands
        if self.mode in SESSION_MODES and conn_id is not None:
            with self.session_lock:
                commands = self.session_commands.get(conn_id, self.commands)
        try:
            return ("command", commands.get_nowait())
        except queue.Empty:
            pass
        try:
            if conn.stream.pending() or select.select(
                    [conn.stream], [], [], 0.02)[0]:
                fr = conn.read_frame()
                if fr is None:
                    return ("eof", "clean")
                return ("frame", fr)
        except ssl.SSLEOFError:
            return ("eof", "ragged")
        except socket.timeout:
            return ("eof", "timeout")
        except (ssl.SSLError, OSError, ValueError):
            return ("eof", "error")
        return ("idle", None)

    def _send_inbound(self, stream, delivery_id, payload, conn_id=None):
        tag = delivery_id.to_bytes(4, "big")
        stream.sendall(A1.frame(
            0, A1.transfer_body(
                PEER_SENDER_HANDLE, delivery_id, tag, False),
            A1.data_message(payload)))
        suffix = f" conn={conn_id}" if self.tagged and conn_id is not None else ""
        note(f"INBOUND {delivery_id} {tag.hex()} {payload.hex()}{suffix}")

    def _report_flow(self, conn, fr, counters, conn_id=None):
        fields = fr["fields"]
        handle = A1.int_of(A1.field(fields, 5))
        delivery_count = A1.int_of(A1.field(fields, 6))
        link_credit = A1.int_of(A1.field(fields, 7))
        drain = A1.bool_of(A1.field(fields, 9))
        drain_text = "-" if drain is None else ("true" if drain else "false")
        shown = lambda value: "-" if value is None else str(value)
        suffix = f" conn={conn_id}" if self.tagged and conn_id is not None else ""
        note(f"FLOW_SENT {shown(handle)} {shown(delivery_count)} "
             f"{shown(link_credit)} {drain_text}{suffix}")
        counters.flow_parsed()

    def _report_disposition(self, conn, fr, counters, conn_id=None):
        fields = fr["fields"]
        role = A1.role_token(A1.field(fields, 1))
        first = A1.int_of(A1.field(fields, 2))
        last = A1.int_of(A1.field(fields, 3))
        settled = A1.bool_of(A1.field(fields, 4))
        state_value = A1.field(fields, 5)
        state = state_word(state_value)
        shown = lambda value: "-" if value is None else str(value)
        settled_text = "-" if settled is None else ("true" if settled else "false")
        suffix = f" conn={conn_id}" if self.tagged and conn_id is not None else ""
        note(f"P1_DISPOSITION role={role} first={shown(first)} "
             f"last={shown(last)} settled={settled_text} state={state}{suffix}"
             f"{rejected_fields_text(state_value)}")
        counters.disposition_parsed()
        if role == "receiver":
            conn.receiver_dispositions.append(
                (role, shown(first), shown(last), settled_text, state))

    def _send_barrier_disposition(self, conn, conn_id, delivery_id):
        items = [A1.enc_bool(True), A1.enc_uint(delivery_id),
                 A1.enc_uint(delivery_id), A1.enc_bool(True),
                 A1.accepted_state()]
        conn.stream.sendall(A1.frame(0, A1.disposition_body_items(items)))
        note(f"DISPOSITION_SENT role=receiver first={delivery_id} "
             f"last={delivery_id} settled=true state=described:36:list:0 "
             f"conn={conn_id}")

    def _report_barrier_transfer(self, conn, conn_id, parsed):
        index = conn.barrier_index
        dispositions = conn.receiver_dispositions
        entries = "-" if not dispositions else "|".join(
            f"{role}:{first}:{last}:{settled}:{state}"
            for role, first, last, settled, state in dispositions)
        self._send_barrier_disposition(conn, conn_id, parsed["delivery_id"])
        note(f"BARRIER {index} count={len(dispositions)} entries={entries}")
        conn.barrier_index = index + 1

    def _reset(self, stream):
        try:
            stream.setsockopt(
                socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
        except OSError:
            pass
        close_quietly(stream)

    def _observe_frame(self, conn, conn_id, fr, counters):
        performative = fr["name"]
        if performative == "flow":
            self._report_flow(conn, fr, counters, conn_id)
        elif performative == "disposition":
            self._report_disposition(conn, fr, counters, conn_id)
        elif performative == "transfer":
            parsed = A1.report_transfer(conn, fr)
            if self.mode == "sv12" and parsed is not None:
                delivery_id = parsed["delivery_id"]
                A1.send_peer_disposition(
                    conn, True, delivery_id, delivery_id, True,
                    A1.accepted_state())
            elif self.mode == "sv7" and parsed is not None:
                self._report_barrier_transfer(conn, conn_id, parsed)
        elif performative == "close":
            dispositions, flows = counters.snapshot()
            note(f"CLOSE_RECEIVED conn={conn_id} "
                 f"dispositions={dispositions} flows={flows}")
            if self.mode in TERMINAL_MODES:
                self._await_tls_eof(conn, conn_id)
            return True
        return False

    def _await_tls_eof(self, conn, conn_id):
        # Read until the client ends the TLS session after its AMQP Close. A
        # clean close_notify yields b""; a ragged TCP end raises SSLEOFError
        # because the server socket was wrapped with suppress_ragged_eofs=False.
        # The timeout only bounds liveness; no assertion is made here.
        stream = conn.stream
        try:
            stream.settimeout(A1.SOCKET_TIMEOUT)
            while True:
                chunk = stream.recv(4096)
                if not chunk:
                    note(f"P1_EOF conn={conn_id} close=true tls=clean")
                    return
                note(f"ERROR conn={conn_id} {len(chunk)} octet(s) after AMQP Close")
                return
        except socket.timeout:
            note(f"ERROR conn={conn_id} timeout waiting for TLS EOF")
        except ssl.SSLEOFError:
            note(f"P1_EOF conn={conn_id} close=true tls=ragged")
        except ssl.SSLError:
            note(f"P1_EOF conn={conn_id} close=true tls=error")
        except OSError:
            note(f"P1_EOF conn={conn_id} close=true tls=error")

    def _drain_available(self, conn, conn_id, counters):
        # Parse frames already flushed to the socket before a RESET drops the
        # connection, so the reported per-connection counts cover every Flow
        # and Disposition the client wrote before issuing RESET.
        while True:
            try:
                if conn.stream.pending() or select.select(
                        [conn.stream], [], [], 0)[0]:
                    fr = conn.read_frame()
                else:
                    break
            except (ssl.SSLError, OSError, ValueError):
                break
            if fr is None:
                break
            if self._observe_frame(conn, conn_id, fr, counters):
                break

    def _serve(self, conn, conn_id, counters):
        stream = conn.stream
        while True:
            kind, value = self._poll(conn, conn_id)
            if kind == "eof":
                if self.mode in TERMINAL_MODES:
                    note(f"P1_EOF conn={conn_id} close=false tls={value}")
                return
            if kind == "idle":
                continue
            if kind == "command":
                name, payload = value
                if name == "SEND":
                    delivery_id, octets = payload
                    self._send_inbound(stream, delivery_id, octets, conn_id)
                elif name == "PROBE":
                    attempts, conns, dispositions, flows = \
                        self.counters.snapshot()
                    note(f"STATS attempts={attempts} conns={conns} "
                         f"dispositions={dispositions} flows={flows}")
                elif name == "SYNC":
                    self._drain_available(conn, conn_id, counters)
                    dispositions, flows = counters.snapshot()
                    note(f"SYNCED conn={conn_id} dispositions={dispositions} "
                         f"flows={flows}")
                elif name == "RESET":
                    self._drain_available(conn, conn_id, counters)
                    dispositions, flows = counters.snapshot()
                    self._reset(stream)
                    note(f"RESET_DONE conn={conn_id} "
                         f"dispositions={dispositions} flows={flows}")
                    return
                continue
            if self._observe_frame(conn, conn_id, value, counters):
                return


MODES = ("sv13", "sv13b", "sv11", "sv1", "sv12", "sv2", "sv3", "sv4",
         "sv5", "sv6", "sv7", "sv8", "sv9", "sv10")


def main(argv):
    if len(argv) == 2 and argv[1] in MODES:
        Peer(argv[1]).run()
        return 0
    note("ERROR bad arguments")
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
