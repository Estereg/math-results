#!/usr/bin/env python3
"""Bonus experiment: are the 3304 worlds derivable when Lemma 1 may only be applied to NON-ADJACENT pairs c != c'
(i.e. for graphs satisfying Ore's condition d(x)+d(y) >= n for non-adjacent x,y)?   usage: ore_mode.py MOD RES"""
import sys, time
from gen_lemmas import classes, variants, build, Impossible
from prover2 import Prover2
LADDER = [(2, 6), (2, 40), (3, 14)]
mod = int(sys.argv[1]); res = int(sys.argv[2])
cl = classes(); tot = 0; opn = 0; hist = {}
for ci, cls in enumerate(cl):
    if ci % mod != res: continue
    t0 = time.time(); seen = set(); dh = {}; fails = []
    for st in variants(cls):
        try: w = build(*cls, st)
        except Impossible: continue
        if w in seen: continue
        seen.add(w); got = None
        for (d, mu) in LADDER:
            P = Prover2(maxunres=mu, ore=True)
            for dd in range(d + 1):
                if P.prove(w, dd): got = dd; break
            if got is not None: break
        dh[got] = dh.get(got, 0) + 1; hist[got] = hist.get(got, 0) + 1; tot += 1
        if got is None: fails.append('.'.join(st)); opn += 1
    print('class %d %s: variants=%d depths=%s open=%d %s (%.0fs)' % (ci, cls, len(seen), dh, len(fails), fails[:3], time.time() - t0)); sys.stdout.flush()
print('TOTAL', tot, 'open', opn, hist)
