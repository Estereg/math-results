#!/bin/sh
# Reproduces the referee audit.  Run from this directory.
#   sh run_all.sh ci     certificate part only (steps 3-4, no external tools, ~3 min)
#   sh run_all.sh        everything; needs nauty's `geng` on PATH (or GENG=/path/to/geng), ~25 min
set -e
MODE=${1:-full}
OUT=${OUT:-out}
mkdir -p "$OUT" certs_json

# STEP 3: classes / worlds re-derived, coverage of the reduction
python3 worlds.py > "$OUT/step3_counts.log"
python3 step3_coverage_complete.py > "$OUT/step3_coverage_complete.log"

# STEP 4: certificates (untrusted pickles -> JSON with a restricted unpickler), checker, roots
python3 -I convert_certs.py ../proof/certs certs_json > "$OUT/convert_certs.log"
python3 step4_roots.py > "$OUT/step4_checker.log"
python3 mutation_test.py 40 3 > "$OUT/mutation_test.log"
python3 semantic_test.py 3000 7 > "$OUT/semantic_test.log"
python3 semantic_negctl.py > "$OUT/semantic_negctl.log"
tail -n 3 "$OUT"/step4_checker.log "$OUT"/step3_counts.log
grep -q "3304" "$OUT/step4_checker.log"

[ "$MODE" = ci ] && exit 0

# STEP 2: Proposition 4 + Key Lemma + section-2 claims, literally, all Dirac graphs
G=${GENG:-geng}
ulimit -v 3000000
gcc -O2 -Wall -o step2_test step2_test.c
for n in 5 6 7 8; do d=$(( (n+1)/2 )); $G -q -d$d $n | ./step2_test 0 > "$OUT/step2_n$n.log"; done
for r in 0 1; do $G -q -d5 9 $r/2 | timeout 1200 ./step2_test 0 > "$OUT/step2_n9_part$r.log"; done
# negative controls (no degree condition): failures must appear
printf 'F?zew\nGCRUVK\n' | ./step2_test 1 > "$OUT/step2_negctl_known.log"
for n in 6 7; do $G -q -c $n | ./step2_test 1 > "$OUT/step2_negctl_allconnected_n$n.log"; done
for n in 5 6 7; do d=$(( (n+1)/2 )); $G -q -d$d $n | timeout 1200 python3 step3_coverage.py > "$OUT/step3_coverage_n$n.log"; done
tail -n 3 "$OUT"/*.log
