#!/usr/bin/env bash
# Sequential leanchecker replay of the given modules. Usage: replay_modules.sh LOG MOD...
set -u
export PATH=$HOME/.elan/bin:$PATH
# LEAN_WRAP: optional command prefix for every Lean process (a lock, a memory cap)
cd "$(dirname "$0")/../../lean"
LOG=$1; shift
for m in "$@"; do
  t0=$(date +%s)
  out=$(${LEAN_WRAP:-} lake env leanchecker "$m" 2>&1)
  rc=$?; t1=$(date +%s)
  echo "$m rc=$rc $((t1-t0))s $(echo "$out" | tail -c 300 | tr '\n' ' ')" | tee -a "$LOG"
done
