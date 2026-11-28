#!/usr/bin/env bash
# Review-4 build and audit. Run from anywhere.
set -u
export PATH=$HOME/.elan/bin:$PATH
R=$(cd "$(dirname "$0")" && pwd)
cd "$R/../../lean"
P=(flock /tmp/mr-lake.lock systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0)
"${P[@]}" lake build FranklTransfer FranklRemarks FranklSmall FranklEquidist > "$R/build.log" 2>&1; echo "build exit $?" >> "$R/build.log"
"${P[@]}" lake env lean AuditF8.lean > "$R/auditF8.out" 2>&1; echo "audit exit $?" >> "$R/auditF8.out"
for M in FranklTransfer FranklRemarks FranklSmall FranklEquidist; do
  "${P[@]}" lake env leanchecker $M > "$R/leanchecker-$M.out" 2>&1; echo "exit $?" >> "$R/leanchecker-$M.out"
done
cd ..
python3 -I scripts/lean_forbidden.py lean > "$R/forbidden.out" 2>&1; echo "exit $?" >> "$R/forbidden.out"
