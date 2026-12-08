#!/bin/sh
# SoftLean gate: fails if the code is not fully checked by the kernel.
# 1. Forbidden constructs in the source (loopholes around the kernel)
# 2. Full rebuild: all proofs, axiom audit, examples; warnings are errors
# 3. Smoke tests of the ledgerd process and of the web server
set -eu
cd "$(dirname "$0")/.."

FORBIDDEN='sorry|native_decide|unsafe|implemented_by|@\[extern|@\[csimp|^[[:space:]]*axiom[[:space:]]|partial def|debug\.skipKernelTC|set_option[[:space:]]+linter'
if grep -rnE "$FORBIDDEN" --include='*.lean' SoftLean Main.lean Server.lean | grep -v '^SoftLean/Audit.lean:'; then
  echo "GATE FAILED: forbidden construct found" >&2
  exit 1
fi

rm -rf .lake/build
lake build --wfail
./scripts/smoke.sh
python3 scripts/web_smoke.py
echo "GATE PASSED"
