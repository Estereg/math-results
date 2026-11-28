#!/usr/bin/env bash
# Sequential leanchecker replay of all KLCertsOre modules, one at a time.
# Usage: replay_certs.sh LOGFILE
set -u
export PATH=$HOME/.elan/bin:$PATH
# LEAN_WRAP: optional command prefix for every Lean process (a lock, a memory cap)
cd "$(dirname "$0")/../../lean"
LOG=$1; : > "$LOG"; FAILS=0
for f in Kazazi/KLCertsOre/K*.lean; do
  m=$(basename "$f" .lean)
  t0=$(date +%s)
  ${LEAN_WRAP:-} lake env leanchecker Kazazi.KLCertsOre.$m > "$LOG.$m.out" 2>&1
  rc=$?; t1=$(date +%s)
  if [ $rc -eq 0 ]; then echo "ok $m $((t1-t0))s" >> "$LOG"; rm -f "$LOG.$m.out"
  else echo "FAIL $m rc=$rc $((t1-t0))s" >> "$LOG"; FAILS=$((FAILS+1)); fi
done
echo "FAILS=$FAILS" >> "$LOG"
