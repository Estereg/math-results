#!/bin/sh
# Reproduces the referee audit.  Run from this directory.  ~20 min total, 1 core
# (the two n=9 halves may be run in parallel).  Every run stays below 20 min.
set -e
ulimit -v 3000000
G=/home/estereg/Descargas/frankl-research/hunt/tools/nauty2_8_9/geng
mkdir -p logs certs_json
gcc -O2 -Wall -o step2_test step2_test.c

# STEP 2: Proposition 4 + Key Lemma + section-2 claims, literally, all Dirac graphs
for n in 5 6 7 8; do d=$(( (n+1)/2 )); $G -q -d$d $n | ./step2_test 0 > logs/step2_n$n.log; done
for r in 0 1; do $G -q -d5 9 $r/2 | timeout 1200 ./step2_test 0 > logs/step2_n9_part$r.log; done
# negative controls (no degree condition): failures must appear
printf 'F?zew\nGCRUVK\n' | ./step2_test 1 > logs/step2_negctl_known.log
for n in 6 7; do $G -q -c $n | ./step2_test 1 > logs/step2_negctl_allconnected_n$n.log; done

# STEP 3: classes / worlds re-derived, coverage of the reduction
python3 worlds.py > logs/step3_counts.log
python3 step3_coverage_complete.py > logs/step3_coverage_complete.log
for n in 5 6 7; do d=$(( (n+1)/2 )); $G -q -d$d $n | timeout 1200 python3 step3_coverage.py > logs/step3_coverage_n$n.log; done

# STEP 4: certificates (untrusted pickles -> JSON in an isolated interpreter), checker, roots
python3 -I convert_certs.py ../agentA/certs certs_json > logs/convert_certs.log
python3 step4_roots.py > logs/step4_checker.log
python3 mutation_test.py 40 3 > logs/mutation_test.log
python3 semantic_test.py 3000 7 > logs/semantic_test.log
python3 semantic_negctl.py > logs/semantic_negctl.log
tail -n 3 logs/*.log
