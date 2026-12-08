#!/usr/bin/env python3
"""Smoke test for the web front end: starts web/server.py on a free port and
checks the API against the built ledgerd. A test, not a proof."""
import json
import socket
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def free_port():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


class Server:
    def __init__(self, journal):
        self.port = free_port()
        self.proc = subprocess.Popen(
            [sys.executable, str(ROOT / "web" / "server.py"),
             "--port", str(self.port), "--journal", str(journal)],
            stdout=subprocess.PIPE, text=True)
        self.banner = self.proc.stdout.readline()  # printed once it listens
        assert "http://localhost" in self.banner, "server did not start"

    def call(self, path, body=None, headers=None, raw=None):
        data = raw if raw is not None else (None if body is None else json.dumps(body).encode())
        h = {"Content-Type": "application/json"} if data is not None else {}
        h.update(headers or {})
        request = urllib.request.Request(f"http://127.0.0.1:{self.port}{path}", data=data, headers=h)
        try:
            with urllib.request.urlopen(request, timeout=10) as r:
                return r.status, r.read()
        except urllib.error.HTTPError as e:
            return e.code, e.read()

    def json(self, *args, **kwargs):
        status, body = self.call(*args, **kwargs)
        return status, json.loads(body)

    def stop(self):
        self.proc.terminate()
        self.proc.wait(timeout=10)


def check(condition, what):
    if not condition:
        print(f"web smoke: FAILED: {what}", file=sys.stderr)
        sys.exit(1)


def post(a, b, amount):
    return {"postings": [{"account": a, "amount": amount}, {"account": b, "amount": -amount}]}


def main():
    with tempfile.TemporaryDirectory() as tmp:
        journal = Path(tmp) / "journal"
        s = Server(journal)
        try:
            status, page = s.call("/")
            check(status == 200 and b"SoftLean Ledger" in page, "page is served")

            status, state = s.json("/api/state")
            check(status == 200 and state["journal"] == [] and state["sum"] == 0, "empty ledger")

            status, a = s.json("/api/post", post(1, 2, 100000))
            check(status == 200 and a == {"ok": True, "entry": 0}, "posting accepted")

            status, a = s.json("/api/post", {"postings": [{"account": 1, "amount": 5}]})
            check(status == 422 and a["reason"] == "unbalanced", "unbalanced rejected")

            status, a = s.json("/api/post", post(3, 1, 200000))
            check(status == 422 and a["reason"] == "belowFloor" and a["account"] == 1, "floor rejected")

            status, a = s.json("/api/reverse", {"entry": 0})
            check(status == 200 and a["entry"] == 1, "reversal accepted")

            status, a = s.json("/api/reverse", {"entry": 0})
            check(status == 422 and a["reason"] == "alreadyReversed", "second reversal rejected")

            # requests the server refuses before they reach ledgerd
            status, _ = s.json("/api/post", raw=b"not json")
            check(status == 400, "invalid JSON refused")
            status, _ = s.json("/api/post", post(1, 2, 1), headers={"Content-Type": "text/plain"})
            check(status == 415, "other content type refused")
            status, _ = s.json("/api/state", headers={"Host": "example.com"})
            check(status == 403, "other host name refused")

            # requests ledgerd refuses; a line break in the body must not
            # shift later answers
            status, a = s.json("/api/post", raw=b'{"postings":\n"x"}')
            check(status == 400 and a["error"] == "badRequest", "malformed postings refused")
            status, a = s.json("/api/post", post(1, 2, 1.5))
            check(status == 400 and a["error"] == "badRequest", "fraction of a cent refused")

            status, state = s.json("/api/state")
            check(len(state["journal"]) == 2 and state["journal"][1]["reversalOf"] == 0,
                  "journal has posting and reversal")
            check([b["balance"] for b in state["balances"]] == [0, 0, 0], "balances back to zero")
        finally:
            s.stop()

        check(journal.read_text() == "0 1 100000 2 -100000\n1 0\n", "journal file")

        s = Server(journal)
        try:
            check("2 entries" in s.banner, "restart loads the journal")
            _, again = s.json("/api/state")
            check(again == state, "same state after restart")
        finally:
            s.stop()

    print("WEB SMOKE TEST PASSED")


if __name__ == "__main__":
    main()
