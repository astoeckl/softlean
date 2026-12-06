#!/bin/sh
# SoftLean-Gate: schlägt fehl, wenn der Code nicht vollständig vom Kernel geprüft ist.
# 1. Verbotene Konstrukte im Quelltext (Schlupflöcher am Kernel vorbei)
# 2. Vollständiger Neubau: alle Beweise, Axiom-Audit, Beispiele; Warnungen sind Fehler
set -eu
cd "$(dirname "$0")/.."

FORBIDDEN='sorry|native_decide|unsafe|implemented_by|@\[extern|@\[csimp|^[[:space:]]*axiom[[:space:]]|partial def|debug\.skipKernelTC|set_option[[:space:]]+linter'
if grep -rnE "$FORBIDDEN" --include='*.lean' SoftLean Main.lean | grep -v '^SoftLean/Audit.lean:'; then
  echo "GATE FEHLGESCHLAGEN: verbotenes Konstrukt gefunden" >&2
  exit 1
fi

rm -rf .lake/build
lake build --wfail
echo "GATE BESTANDEN"
