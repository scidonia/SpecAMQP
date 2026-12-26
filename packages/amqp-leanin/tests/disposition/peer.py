#!/usr/bin/env python3
"""Independent loopback peer for the AmqpLeanIn disposition contracts.

The peer binds a TLS listener on 127.0.0.1 with an ephemeral port, prints
`READY <port>`, and drives one fixed scenario mode: `ds2-reject-error`,
`ds3-send-outcome`, `ds4a-detach-error`, `ds4b-connection-loss`,
`ds5-handler-disposition`, `ds6a-typed-fault`, or `ds6b-raw-fault`. It parses
the client's frames, sends the fixed peer transfers, dispositions, and detach,
and reports the parsed wire fields. It makes no assertions. Socket timeouts
bound only setup, teardown, and liveness; no non-loopback address, generated
certificate, randomness, real clock, or elapsed-time check is used.

Fixtures are the repository's fixed PEM files under ../channel/fixtures, read
read-only. The AMQP value and frame codec helpers are loaded read-only from
../client/peer.py.

Report lines (space-separated tokens, stable for the driver):

  READY <port>
  OUTBOUND <delivery-id> <tag-hex> <message-format> <data-hex> <other-section-count>
  INBOUND <delivery-id> <tag-hex> <payload-hex>
  P1_DISPOSITION role=<role> first=<first> last=<last> settled=<settled>
      state=<state> rejected_fields=<n|-> error_fields=<n|->
      error_condition=<sym|-> error_description=<str|-> info=<absent|present>
  DISPOSITION_SENT role=<role> first=<first> last=<last> settled=<settled>
      state=<state> rejected_fields=<n|-> error_fields=<n|->
      error_condition=<sym|-> error_description=<str|-> info=<absent|present>
  DETACH_SENT handle=<handle> closed=<true|false>
      error_condition=<sym|-> error_description=<str|->
  CLOSE_RECEIVED conn=<n> dispositions=<n>
  TEARDOWN eof|closed|timeout

`state` is `accepted`, `released`, `rejected`, or `other:<name>`. For a
rejected state, `rejected_fields` is the rejected state's field count and the
rejected state's error fields are the described `error` composite's field
count and parsed condition symbol, description string, and optional info
presence; for the other states, the error fields report `-`/`-`/`-`/`absent`.
"""

import importlib.util
import pathlib
import socket
import ssl
import sys

# Loading the client codec read-only must not write bytecode caches into the
# existing tests/client contract directory.
sys.dont_write_bytecode = True

_HERE = pathlib.Path(__file__).resolve().parent


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


CP = _load("disposition_client_peer_codec", _HERE.parent / "client" / "peer.py")

CERT_FILE = _HERE.parent / "channel" / "fixtures" / "trusted-leaf.pem"
KEY_FILE = _HERE.parent / "channel" / "fixtures" / "trusted-leaf-key.pem"

PEER_SENDER_HANDLE = CP.PEER_SENDER_HANDLE
PEER_RECEIVER_HANDLE = CP.PEER_RECEIVER_HANDLE
PEER_SENDER_INITIAL_DELIVERY_COUNT = CP.SENDER_INITIAL_DELIVERY_COUNT
PEER_SESSION_INCOMING_WINDOW = CP.PEER_SESSION_INCOMING_WINDOW
PEER_SESSION_OUTGOING_WINDOW = CP.PEER_SESSION_OUTGOING_WINDOW
PEER_SENDER_CREDIT = 8

OUTCOME_ACCEPTED = 0x24
OUTCOME_REJECTED = 0x25
OUTCOME_RELEASED = 0x26
OUTCOME_MODIFIED = 0x27
ERROR_DESCRIPTOR = 0x1D
DETACH_DESCRIPTOR = 0x16

STATE_NAMES = {
    OUTCOME_ACCEPTED: "accepted",
    OUTCOME_REJECTED: "rejected",
    OUTCOME_RELEASED: "released",
    OUTCOME_MODIFIED: "modified",
}

MODES = (
    "ds2-reject-error",
    "ds3-send-outcome",
    "ds4a-detach-error",
    "ds4b-connection-loss",
    "ds5-handler-disposition",
    "ds6a-typed-fault",
    "ds6b-raw-fault",
)


def note(line):
    print(line, flush=True)


def fixed_payload(size, mul, add):
    return bytes(((i * mul) + add) & 0xFF for i in range(size))


DSP_D0 = fixed_payload(19, 17, 5)
DSP_D1 = fixed_payload(31, 23, 11)
DSP_A = fixed_payload(41, 29, 7)
DSP_B = fixed_payload(67, 37, 19)
DSP_C = fixed_payload(23, 13, 3)
DSP_D = fixed_payload(11, 3, 9)
DSP_H0 = fixed_payload(19, 17, 5)
DSP_H1 = fixed_payload(31, 23, 11)
DSP_H2 = fixed_payload(23, 13, 3)

DS2_CONDITION = "synthetic:loopback-condition"
DS2_DESCRIPTION = "synthetic loopback rejection"
DS3_CONDITION = "synthetic:send-rejected"
DS3_DESCRIPTION = "synthetic send rejection"
DS4A_CONDITION = "synthetic:detach-condition"
DS4A_DESCRIPTION = "synthetic detach description"

DISPOSITION_KEYS = (
    "role", "first", "last", "settled", "state", "rejected_fields",
    "error_fields", "error_condition", "error_description", "info",
)


def error_value(condition, description):
    return CP.enc_described(ERROR_DESCRIPTOR, CP.enc_list([
        CP.enc_sym(condition), CP.enc_str(description)]))


def accepted_outcome():
    return CP.enc_described(OUTCOME_ACCEPTED, CP.enc_list([]))


def rejected_outcome(condition, description):
    return CP.enc_described(OUTCOME_REJECTED, CP.enc_list([
        error_value(condition, description)]))


def detach_error_body(handle, closed, condition, description):
    return CP.enc_described(DETACH_DESCRIPTOR, CP.enc_list([
        CP.enc_uint(handle), CP.enc_bool(closed),
        error_value(condition, description)]))


def describe_state(value):
    """Classify a disposition state value into its report fields."""
    if value is None or value[0] == "null":
        return ("other:absent", "-", "-", "-", "-", "absent")
    if value[0] != "described":
        return ("other:non-described", "-", "-", "-", "-", "absent")
    code = CP.int_of(value[1])
    name = STATE_NAMES.get(code)
    if name == "rejected":
        body = value[2]
        fields = body[1] if body[0] == "list" else []
        rejected_fields = len(fields)
        error = CP.field(fields, 1)
        if error is None or error[0] == "null":
            return ("rejected", str(rejected_fields), "-", "-", "-", "absent")
        if error[0] == "described" and CP.int_of(error[1]) == ERROR_DESCRIPTOR:
            error_body = error[2]
            error_fields = error_body[1] if error_body[0] == "list" else []
            condition_value = CP.field(error_fields, 1)
            description_value = CP.field(error_fields, 2)
            condition = (f"sym:{condition_value[1]}"
                         if condition_value and condition_value[0] == "sym"
                         else "-")
            description = (f"str:{description_value[1]}"
                           if description_value and description_value[0] == "str"
                           else "-")
            info_value = CP.field(error_fields, 3)
            info = ("present"
                    if info_value is not None and info_value[0] != "null"
                    else "absent")
            return ("rejected", str(rejected_fields), str(len(error_fields)),
                    condition, description, info)
        return ("rejected", str(rejected_fields), "-", "-", "-", "absent")
    if name in ("accepted", "released"):
        return (name, "-", "-", "-", "-", "absent")
    if name is not None:
        return (f"other:{name}", "-", "-", "-", "-", "absent")
    if code is None:
        return ("other:unknown", "-", "-", "-", "-", "absent")
    return (f"other:{code}", "-", "-", "-", "-", "absent")


def disposition_tokens(fields):
    role = CP.role_token(CP.field(fields, 1))
    first = CP.field_canonical(fields, 2)
    last = CP.field_canonical(fields, 3)
    settled = CP.bool_token(CP.field(fields, 4))
    state, rejected_fields, error_fields, condition, description, info = (
        describe_state(CP.field(fields, 5)))
    return (f"role={role} first={first} last={last} settled={settled} "
            f"state={state} rejected_fields={rejected_fields} "
            f"error_fields={error_fields} error_condition={condition} "
            f"error_description={description} info={info}")


def note_disposition(word, fields):
    note(word + " " + disposition_tokens(fields))


def send_peer_disposition(conn, role_receiver, first, last, settled,
                          state_bytes):
    items = [CP.enc_bool(role_receiver), CP.enc_uint(first), CP.enc_uint(last),
             CP.enc_bool(settled), state_bytes]
    conn.stream.sendall(CP.frame(0, CP.disposition_body_items(items)))
    state_value, _ = CP.read_value(state_bytes, 0)
    role = "receiver" if role_receiver else "sender"
    settled_text = "true" if settled else "false"
    state, rejected_fields, error_fields, condition, description, info = (
        describe_state(state_value))
    note(f"DISPOSITION_SENT role={role} first={first} last={last} "
         f"settled={settled_text} state={state} "
         f"rejected_fields={rejected_fields} error_fields={error_fields} "
         f"error_condition={condition} error_description={description} "
         f"info={info}")


def server_context():
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    ctx.load_cert_chain(str(CERT_FILE), str(KEY_FILE))
    ctx.minimum_version = ssl.TLSVersion.TLSv1_2
    return ctx


def amqp_handshake(conn):
    head = conn.recv_exact(8)
    if head is None or head != CP.AMQP_HEADER:
        raise ValueError("protocol header not received")
    conn.stream.sendall(CP.AMQP_HEADER)
    opened = conn.read_frame()
    if opened is None or opened["name"] != "open":
        raise ValueError("open not received")
    conn.stream.sendall(CP.frame(0, CP.open_body("amqp-leanin-disposition-peer")))
    begun = conn.read_frame()
    if begun is None or begun["name"] != "begin":
        raise ValueError("begin not received")
    conn.stream.sendall(CP.frame(0, CP.begin_body(
        0, PEER_SESSION_INCOMING_WINDOW, PEER_SESSION_OUTGOING_WINDOW)))
    for _ in range(2):
        attached = conn.read_frame()
        if attached is None or attached["name"] != "attach":
            raise ValueError("attach not received")
    conn.stream.sendall(CP.frame(0, CP.attach_body(
        "receive", PEER_SENDER_HANDLE, False,
        PEER_SENDER_INITIAL_DELIVERY_COUNT)))
    conn.stream.sendall(CP.frame(0, CP.attach_body(
        "send", PEER_RECEIVER_HANDLE, True)))
    conn.stream.sendall(CP.frame(0, CP.flow_body(
        0, PEER_SESSION_INCOMING_WINDOW, 0, PEER_SESSION_OUTGOING_WINDOW,
        PEER_RECEIVER_HANDLE, 0, PEER_SENDER_CREDIT)))


def send_inbound_transfer(conn, delivery_id, payload):
    tag = delivery_id.to_bytes(4, "big")
    conn.stream.sendall(CP.frame(
        0, CP.transfer_body(PEER_SENDER_HANDLE, delivery_id, tag, False),
        CP.data_message(payload)))
    note(f"INBOUND {delivery_id} {tag.hex()} {payload.hex()}")


def read_teardown(conn):
    try:
        while True:
            frame = conn.read_frame()
            if frame is None:
                note("TEARDOWN eof")
                return
    except socket.timeout:
        note("TEARDOWN timeout")
    except ssl.SSLEOFError:
        note("TEARDOWN closed")
    except (OSError, ValueError):
        note("TEARDOWN closed")


def wait_for_close(conn, conn_no, client_dispositions=0):
    while True:
        try:
            frame = conn.read_frame()
        except socket.timeout:
            note("TEARDOWN timeout")
            return
        except ssl.SSLEOFError:
            note("TEARDOWN closed")
            return
        except (OSError, ValueError):
            note("TEARDOWN closed")
            return
        if frame is None:
            note("TEARDOWN eof")
            return
        name = frame["name"]
        if name == "disposition":
            note_disposition("P1_DISPOSITION", frame["fields"])
            client_dispositions += 1
        elif name == "transfer":
            CP.report_transfer(conn, frame)
        elif name == "close":
            note(f"CLOSE_RECEIVED conn={conn_no} "
                 f"dispositions={client_dispositions}")
            read_teardown(conn)
            return


def read_until_disposition(conn, client_dispositions):
    while True:
        try:
            frame = conn.read_frame()
        except socket.timeout:
            note("TEARDOWN timeout")
            return (client_dispositions, False)
        except ssl.SSLEOFError:
            note("TEARDOWN closed")
            return (client_dispositions, False)
        except (OSError, ValueError):
            note("TEARDOWN closed")
            return (client_dispositions, False)
        if frame is None:
            note("TEARDOWN eof")
            return (client_dispositions, False)
        name = frame["name"]
        if name == "disposition":
            note_disposition("P1_DISPOSITION", frame["fields"])
            return (client_dispositions + 1, True)
        if name == "transfer":
            CP.report_transfer(conn, frame)
        elif name == "close":
            note(f"CLOSE_RECEIVED conn=1 "
                 f"dispositions={client_dispositions}")
            read_teardown(conn)
            return (client_dispositions, False)


def mode_ds5_handler_disposition(conn):
    amqp_handshake(conn)
    client_dispositions = 0
    for delivery_id, payload in ((0, DSP_H0), (1, DSP_H1), (2, DSP_H2)):
        send_inbound_transfer(conn, delivery_id, payload)
        client_dispositions, seen = read_until_disposition(
            conn, client_dispositions)
        if not seen:
            return
    wait_for_close(conn, 1, client_dispositions)


def mode_ds6_fault(conn, fault_payload):
    amqp_handshake(conn)
    client_dispositions = 0
    send_inbound_transfer(conn, 0, DSP_H0)
    client_dispositions, seen = read_until_disposition(
        conn, client_dispositions)
    if not seen:
        return
    send_inbound_transfer(conn, 1, fault_payload)
    wait_for_close(conn, 1, client_dispositions)


def mode_ds6a_typed_fault(conn):
    mode_ds6_fault(conn, DSP_H1)


def mode_ds6b_raw_fault(conn):
    mode_ds6_fault(conn, DSP_H2)


def mode_ds2_reject_error(conn):
    amqp_handshake(conn)
    send_inbound_transfer(conn, 0, DSP_D0)
    send_inbound_transfer(conn, 1, DSP_D1)
    wait_for_close(conn, 1)


def mode_ds3_send_outcome(conn):
    amqp_handshake(conn)
    client_dispositions = 0
    sent_for = set()
    while True:
        try:
            frame = conn.read_frame()
        except socket.timeout:
            note("TEARDOWN timeout")
            return
        except ssl.SSLEOFError:
            note("TEARDOWN closed")
            return
        except (OSError, ValueError):
            note("TEARDOWN closed")
            return
        if frame is None:
            note("TEARDOWN eof")
            return
        name = frame["name"]
        if name == "transfer":
            parsed = CP.report_transfer(conn, frame)
            if parsed is None:
                return
            delivery_id = parsed["delivery_id"]
            if delivery_id in sent_for:
                continue
            sent_for.add(delivery_id)
            if delivery_id == 0:
                send_peer_disposition(conn, True, 0, 0, True,
                                      accepted_outcome())
            elif delivery_id == 1:
                send_peer_disposition(conn, True, 1, 1, True,
                                      accepted_outcome())
            elif delivery_id == 2:
                send_peer_disposition(
                    conn, True, 2, 2, True,
                    rejected_outcome(DS3_CONDITION, DS3_DESCRIPTION))
        elif name == "disposition":
            note_disposition("P1_DISPOSITION", frame["fields"])
            client_dispositions += 1
        elif name == "close":
            note(f"CLOSE_RECEIVED conn=1 "
                 f"dispositions={client_dispositions}")
            read_teardown(conn)
            return


def mode_ds4a_detach_error(conn):
    amqp_handshake(conn)
    client_dispositions = 0
    sent_detach = False
    while True:
        try:
            frame = conn.read_frame()
        except socket.timeout:
            note("TEARDOWN timeout")
            return
        except ssl.SSLEOFError:
            note("TEARDOWN closed")
            return
        except (OSError, ValueError):
            note("TEARDOWN closed")
            return
        if frame is None:
            note("TEARDOWN eof")
            return
        name = frame["name"]
        if name == "transfer":
            parsed = CP.report_transfer(conn, frame)
            if parsed is None:
                return
            if not sent_detach:
                sent_detach = True
                handle = PEER_RECEIVER_HANDLE
                conn.stream.sendall(CP.frame(0, detach_error_body(
                    handle, True, DS4A_CONDITION, DS4A_DESCRIPTION)))
                note(f"DETACH_SENT handle={handle} closed=true "
                     f"error_condition=sym:{DS4A_CONDITION} "
                     f"error_description=str:{DS4A_DESCRIPTION}")
        elif name == "disposition":
            note_disposition("P1_DISPOSITION", frame["fields"])
            client_dispositions += 1
        elif name == "close":
            note(f"CLOSE_RECEIVED conn=1 "
                 f"dispositions={client_dispositions}")
            read_teardown(conn)
            return


def mode_ds4b_connection_loss(conn):
    amqp_handshake(conn)
    client_dispositions = 0
    while True:
        try:
            frame = conn.read_frame()
        except socket.timeout:
            note("TEARDOWN timeout")
            return
        except ssl.SSLEOFError:
            note("TEARDOWN closed")
            return
        except (OSError, ValueError):
            note("TEARDOWN closed")
            return
        if frame is None:
            note("TEARDOWN eof")
            return
        name = frame["name"]
        if name == "transfer":
            parsed = CP.report_transfer(conn, frame)
            if parsed is None:
                return
            break
        elif name == "disposition":
            note_disposition("P1_DISPOSITION", frame["fields"])
            client_dispositions += 1
        elif name == "close":
            note(f"CLOSE_RECEIVED conn=1 "
                 f"dispositions={client_dispositions}")
            read_teardown(conn)
            return
    # Close the TLS transport with no AMQP Close and no disposition.
    CP.close_quietly(conn)
    note("TEARDOWN eof")


MODE_HANDLERS = {
    "ds2-reject-error": mode_ds2_reject_error,
    "ds3-send-outcome": mode_ds3_send_outcome,
    "ds4a-detach-error": mode_ds4a_detach_error,
    "ds4b-connection-loss": mode_ds4b_connection_loss,
    "ds5-handler-disposition": mode_ds5_handler_disposition,
    "ds6a-typed-fault": mode_ds6a_typed_fault,
    "ds6b-raw-fault": mode_ds6b_raw_fault,
}


def run(mode):
    ctx = server_context()
    srv, port = CP.listen_v4()
    note(f"READY {port}")
    failed = False
    try:
        conn = CP.accept_tls(srv, ctx, report_connection=False)
        if conn is None:
            return 0
        try:
            MODE_HANDLERS[mode](conn)
        except (ssl.SSLEOFError, OSError, ValueError, IndexError) as exc:
            note(f"ERROR {type(exc).__name__}: {exc}")
            failed = True
        finally:
            CP.close_quietly(conn)
        return 2 if failed else 0
    finally:
        srv.close()


def main(argv):
    if len(argv) == 2 and argv[1] in MODES:
        return run(argv[1])
    note("ERROR bad arguments")
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
