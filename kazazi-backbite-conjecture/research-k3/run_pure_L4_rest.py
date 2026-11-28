#!/usr/bin/env python3
"""The pure (L4) worlds that are not split-free in M_3: try Lemma-1 splits (depth <= 2) with (L3)-chain leaves."""
import sys, time, pickle, collections
from multiprocessing import Pool
from pure import pure_worlds
from arr import component_test
from search import Search
ORE = '--ore' in sys.argv
def work(item):
    cw, (w, seq, shapes) = item
    if component_test(w, 3)[0] is not None: return None
    S = Search(3, ore=ORE)
    for d in range(1, 3):
        if S.prove(w, d): return cw, d, S.size(w), seq, shapes
    return cw, None, None, seq, shapes
if __name__ == '__main__':
    pw = pure_worlds(4); t0 = time.time()
    with Pool(2) as P:
        res = [r for r in P.imap_unordered(work, list(pw.items()), chunksize=50) if r is not None]
    h = collections.Counter(r[1] for r in res)
    print('pure L4 worlds not split-free: %d; with splits, depth: %s; split nodes %d; %.0fs' % (len(res), dict(h), sum(r[2][0] for r in res if r[2]), time.time() - t0))
    for r in res:
        if r[1] is None: print('  OPEN', r[3], r[4])
