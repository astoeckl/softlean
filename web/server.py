#!/usr/bin/env python3
"""Web front end for ledgerd (NOT verified).

Starts one ledgerd process and serves a single page plus a small JSON API.
Every decision about the ledger is made by ledgerd; this file only carries
requests to it and responses back. It uses the Python standard library only.

Usage: python3 web/server.py [--chart FILE] [--journal FILE] [--port N]
"""
import argparse
import json
import subprocess
import sys
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MAX_BODY = 64 * 1024

# HTTP status for each kind of ledgerd failure
STATUS = {"rejected": 422, "badRequest": 400, "storage": 500}


class LedgerDown(Exception):
    pass


class Ledger:
    """One ledgerd process; one request line in, one response line out."""

    def __init__(self, binary, chart, journal):
        self.lock = threading.Lock()
        self.proc = subprocess.Popen(
            [str(binary), str(chart), str(journal)],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            text=True, encoding="utf-8", bufsize=1)
        ready = self.proc.stdout.readline()
        if not ready:
            raise LedgerDown(self.proc.stderr.read().strip() or "ledgerd did not start")
        self.entries = json.loads(ready).get("entries", 0)

    def _ask(self, request):
        # json.dumps never emits a line break, so one request is one line
        self.proc.stdin.write(json.dumps(request) + "\n")
        self.proc.stdin.flush()
        line = self.proc.stdout.readline()
        if not line:
            raise LedgerDown("ledgerd has stopped")
        return json.loads(line)

    def ask(self, *requests):
        """Sends the requests without another one getting in between."""
        try:
            with self.lock:
                return [self._ask(r) for r in requests]
        except (BrokenPipeError, ValueError) as e:
            raise LedgerDown(str(e)) from e

    def close(self):
        try:
            self.proc.stdin.close()
            self.proc.wait(timeout=5)
        except Exception:
            self.proc.kill()


def make_handler(ledger, page, port):
    hosts = {f"localhost:{port}", f"127.0.0.1:{port}"}

    class Handler(BaseHTTPRequestHandler):
        server_version = "softlean-web"

        def log_message(self, *args):
            pass

        def send(self, status, body, content_type="application/json"):
            data = body if isinstance(body, bytes) else json.dumps(body).encode()
            self.send_response(status)
            self.send_header("Content-Type", content_type)
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(data)

        def bad(self, message, status=400):
            self.send(status, {"ok": False, "error": "badRequest", "message": message})

        def local(self):
            # refuse requests that reach this server under another name
            if self.headers.get("Host") in hosts:
                return True
            self.bad("unexpected Host header", 403)
            return False

        def do_GET(self):
            if not self.local():
                return
            if self.path == "/":
                self.send(200, page, "text/html; charset=utf-8")
            elif self.path == "/api/state":
                try:
                    balances, journal = ledger.ask({"op": "balances"}, {"op": "journal"})
                except LedgerDown as e:
                    self.send(502, {"ok": False, "error": "down", "message": str(e)})
                    return
                self.send(200, {"ok": True, "balances": balances["balances"],
                                "sum": balances["sum"], "journal": journal["journal"]})
            else:
                self.bad("not found", 404)

        def do_POST(self):
            if not self.local():
                return
            # a JSON content type keeps other sites from posting through a form
            if self.headers.get("Content-Type", "").split(";")[0].strip() != "application/json":
                self.bad("Content-Type must be application/json", 415)
                return
            try:
                length = int(self.headers.get("Content-Length", ""))
            except ValueError:
                self.bad("Content-Length required", 411)
                return
            if length < 0 or length > MAX_BODY:
                self.bad("request too large", 413)
                return
            try:
                body = json.loads(self.rfile.read(length))
            except ValueError:
                self.bad("body is not JSON")
                return
            if not isinstance(body, dict):
                self.bad("body must be an object")
                return
            if self.path == "/api/post":
                request = {"op": "post", "postings": body.get("postings")}
            elif self.path == "/api/reverse":
                request = {"op": "reverse", "entry": body.get("entry")}
            else:
                self.bad("not found", 404)
                return
            try:
                (answer,) = ledger.ask(request)
            except LedgerDown as e:
                self.send(502, {"ok": False, "error": "down", "message": str(e)})
                return
            status = 200 if answer.get("ok") else STATUS.get(answer.get("error"), 500)
            self.send(status, answer)

    return Handler


def main():
    p = argparse.ArgumentParser(description="Web front end for ledgerd")
    p.add_argument("--chart", default=ROOT / "examples" / "chart.json")
    p.add_argument("--journal", default="journal.txt")
    p.add_argument("--port", type=int, default=8080)
    p.add_argument("--ledgerd", default=ROOT / ".lake" / "build" / "bin" / "ledgerd")
    args = p.parse_args()

    if not Path(args.ledgerd).exists():
        sys.exit(f"{args.ledgerd} not found; run `lake build` first")
    try:
        ledger = Ledger(args.ledgerd, args.chart, args.journal)
    except LedgerDown as e:
        sys.exit(f"ledgerd: {e}")

    page = (Path(__file__).resolve().parent / "index.html").read_bytes()
    # local use only: no login, so the server listens on this machine alone
    server = ThreadingHTTPServer(("127.0.0.1", args.port), make_handler(ledger, page, args.port))
    print(f"ledger with {ledger.entries} entries on http://localhost:{args.port}", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()
        ledger.close()


if __name__ == "__main__":
    main()
