#!/bin/bash
# Compile the Liu library module by module and run the audits, one Lean process at a time.
# Equivalent to `lake build Liu` + `lake env lean` on Liu/Audit.lean, Liu/AuditMeasure.lean, Liu/AuditCoercive.lean,
# Liu/AuditTheoremB.lean and Liu/AuditRepair.lean.
#
# Environment:
#   OUT        directory for the audit outputs (default: a new temporary directory). The committed outputs are
#              in liu-psd-hypothesis/verify/; OUT=liu-psd-hypothesis/verify (from the repository root) refreshes them.
#   LEAN_WRAP  optional command prefix for every Lean process, for example a lock and a memory cap:
#              LEAN_WRAP='flock <lockfile> systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0'
set -e
OUT=${OUT:-$(mktemp -d)}
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
cd "$(dirname "$0")/../../lean"
export PATH=$HOME/.elan/bin:$PATH
run() { ${LEAN_WRAP:-} lake env lean "$@"; }
for m in LiuHead Liu.Defs Liu.Series Liu.Coeff Liu.HeadData Liu.Head Liu.HeadPSD Liu.Tail Liu.Main Liu.Measure Liu.Lemma11Measure Liu.Coercive \
         Liu.PowSeries2 Liu.OExpand Liu.TheoremB Liu.OValues Liu.Diverge Liu.Repair Liu; do
  f=$(echo $m | tr . /).lean; o=.lake/build/lib/lean/$(echo $m | tr . /)
  mkdir -p "$(dirname $o)"; echo "== $m"; run -o $o.olean -i $o.ilean $f > /dev/null
done
run Liu/Audit.lean > "$OUT/lean_audit.out"
run Liu/AuditMeasure.lean > "$OUT/lean_audit_measure.out"
run Liu/AuditCoercive.lean > "$OUT/lean_audit_coercive.out"
run Liu/AuditTheoremB.lean > "$OUT/lean_audit_theoremB.out"
run Liu/AuditRepair.lean > "$OUT/lean_audit_repair.out"
echo "audit outputs in $OUT"
