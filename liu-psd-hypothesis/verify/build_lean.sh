#!/bin/bash
# Compile the Liu library module by module and run the audits, one Lean process at a time.
# Equivalent to `lake build Liu` + `lake env lean` on Liu/Audit.lean, Liu/AuditMeasure.lean, Liu/AuditCoercive.lean,
# Liu/AuditTheoremB.lean and Liu/AuditRepair.lean.
# Every Lean process runs under the shared lock in a systemd scope capped at 7 GB of RAM, no swap.
set -e
cd "$(dirname "$0")/../../lean"
export PATH=$HOME/.elan/bin:$PATH
run() { flock /tmp/mr-lake.lock systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0 lake env lean "$@"; }
for m in LiuHead Liu.Defs Liu.Series Liu.Coeff Liu.HeadData Liu.Head Liu.HeadPSD Liu.Tail Liu.Main Liu.Measure Liu.Lemma11Measure Liu.Coercive \
         Liu.PowSeries2 Liu.OExpand Liu.TheoremB Liu.OValues Liu.Diverge Liu.Repair Liu; do
  f=$(echo $m | tr . /).lean; o=.lake/build/lib/lean/$(echo $m | tr . /)
  mkdir -p "$(dirname $o)"; echo "== $m"; run -o $o.olean -i $o.ilean $f > /dev/null
done
run Liu/Audit.lean > ../liu-psd-hypothesis/verify/lean_audit.out
run Liu/AuditMeasure.lean > ../liu-psd-hypothesis/verify/lean_audit_measure.out
run Liu/AuditCoercive.lean > ../liu-psd-hypothesis/verify/lean_audit_coercive.out
run Liu/AuditTheoremB.lean > ../liu-psd-hypothesis/verify/lean_audit_theoremB.out
run Liu/AuditRepair.lean > ../liu-psd-hypothesis/verify/lean_audit_repair.out
