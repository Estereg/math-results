#!/bin/sh
# Concrete replay tests (see replay.py). Splits each graph list into chunks and runs them in parallel.
# usage: sh run_tests.sh   (writes logs/replay_*.log)
cd "$(dirname "$0")"
mkdir -p logs/parts chunks
job() {  # name mode R oreflag file nchunks
  name=$1; mode=$2; R=$3; ore=$4; f=$5; nc=$6
  split -n l/$nc -d -a 3 "$f" chunks/$name.
  for c in chunks/$name.*; do echo "$mode $R $ore $c logs/parts/$(basename $c).log"; done
}
{
  job dirac7pairs pairs 0 --dirac graphs/dirac7.g6 29
  job dirac8pairs pairs 40 --dirac graphs/dirac8.g6 40
  job dirac9pairs pairs 8 --dirac graphs/dirac9.g6 60
  job ore5pairs pairs 0 --ore graphs/ore5.g6 1
  job ore6pairs pairs 0 --ore graphs/ore6.g6 2
  job ore7pairs pairs 0 --ore graphs/ore7.g6 20
  job ore8pairs pairs 20 --ore graphs/ore8.g6 30
  job ore9pairs pairs 3 --ore graphs/ore9.g6 60
  job dirac7kl kl 0 --dirac graphs/dirac7.g6 29
  job dirac8kl kl 3 --dirac graphs/dirac8.g6 40
  job dirac9kl kl 1 --dirac graphs/dirac9.g6 60
  job ore7kl kl 0 --ore graphs/ore7.g6 20
  job ore8kl kl 2 --ore graphs/ore8.g6 30
  job ore9kl kl 1 --ore graphs/ore9.g6 60
} > chunks/jobs.txt
xargs -P 10 -L 1 sh -c 'python3 replay.py $0 $1 $2 < $3 > $4 2>&1 || echo "FAILED $3" >> logs/parts/FAILURES' < chunks/jobs.txt
echo done
