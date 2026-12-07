#!/bin/sh
# Smoke test for ledgerd: runs a fixed sequence of requests against the built
# binary and compares the responses with the expected ones. Then restarts on
# the journal file that was written, and finally on a manipulated one.
set -eu
cd "$(dirname "$0")/.."

BIN=.lake/build/bin/ledgerd
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

"$BIN" examples/chart.json "$tmp/journal" < scripts/smoke.requests > "$tmp/out"
diff -u scripts/smoke.expected "$tmp/out"

printf '0 1 100000 2 -100000\n0 3 20000 1 -20000\n1 1\n' > "$tmp/journal.expected"
diff -u "$tmp/journal.expected" "$tmp/journal"

# restart: the journal is loaded and the balances are the same
echo '{"op":"balances"}' | "$BIN" examples/chart.json "$tmp/journal" > "$tmp/out2"
head -1 "$tmp/out2" | grep -q '"entries":3'
grep '"balances"' "$tmp/out" > "$tmp/balances"
tail -1 "$tmp/out2" | diff -u "$tmp/balances" -

# a journal file with a request that breaks the rules is refused
printf '1 1\n' >> "$tmp/journal"
if echo '{"op":"balances"}' | "$BIN" examples/chart.json "$tmp/journal" > /dev/null 2> "$tmp/err"; then
  echo "smoke: manipulated journal was accepted" >&2
  exit 1
fi
grep -q 'already been reversed' "$tmp/err"

echo "SMOKE TEST PASSED"
