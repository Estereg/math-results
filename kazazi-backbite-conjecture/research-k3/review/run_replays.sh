#!/bin/sh
# Full replay runs of this review (task 4). 12 cores.
cd "$(dirname "$0")"
for s in 11 12 13; do
  python3 -I replay_check.py dirac pairs 700 $s > logs/replay_dirac_pairs_$s.log 2>&1 &
  python3 -I replay_check.py ore   pairs 600 $s > logs/replay_ore_pairs_$s.log 2>&1 &
  python3 -I replay_check.py dirac kl   3000 $s > logs/replay_dirac_kl_$s.log 2>&1 &
  python3 -I replay_check.py ore   kl   3000 $s > logs/replay_ore_kl_$s.log 2>&1 &
done
wait
python3 -I replay_check.py ore pairs 600 21 --cross > logs/replay_ore_pairs_cross_21.log 2>&1
python3 -I replay_check.py weak pairs 400 31 > logs/replay_weak_pairs_31.log 2>&1
python3 -I replay_check.py weak kl 1000 32 > logs/replay_weak_kl_32.log 2>&1
