#!/usr/bin/env bash
# Review-2 Lean run: build, audits, leanchecker, forbidden-token scan.
set -u
export PATH=$HOME/.elan/bin:$PATH
OUT=$(cd "$(dirname "$0")" && pwd)
cd "$OUT/../../lean"
# optional wrapper for every Lean process, e.g. LEAN_WRAP='flock <lockfile> systemd-run --user --scope -q -p MemoryMax=7G'
read -r -a P <<< "${LEAN_WRAP:-}"
{ time "${P[@]}" lake build Liu LiuHead; echo "exit=$?"; } > "$OUT/build.out" 2>&1
for f in Audit AuditMeasure AuditCoercive AuditTheoremB; do
  { time "${P[@]}" lake env lean Liu/$f.lean; echo "exit=$?"; } > "$OUT/$f.out" 2>&1
done
: > "$OUT/leanchecker.out"
for m in LiuHead $(ls Liu/*.lean | sed 's#/#.#; s#\.lean$##' | grep -v Audit); do
  { echo "=== $m"; time "${P[@]}" lake env leanchecker $m; echo "exit=$?"; } >> "$OUT/leanchecker.out" 2>&1
done
cd ..
{ python3 -I scripts/lean_forbidden.py lean; echo "exit=$?"; } > "$OUT/forbidden.out" 2>&1
echo finished
