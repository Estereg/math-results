#!/usr/bin/env python3
"""Prove the pure (L_k) worlds in the macro calculus M_{k-1}: leaves = chains of (L_{k-1})-steps, inner = Lemma 1."""
import sys, time, pickle, collections
from multiprocessing import Pool
from pure import pure_worlds
from search import Search
K = int(sys.argv[1]); MAXD = int(sys.argv[2]) if len(sys.argv) > 2 else 2
ORE = '--ore' in sys.argv
def work(item):
    cw, (w, seq, shapes) = item
    S = Search(K - 1, ore=ORE)
    for d in range(MAXD + 1):
        if S.prove(w, d):
            return cw, d, S.size(w), S.export(w), seq, shapes
    return cw, None, None, None, seq, shapes
if __name__ == '__main__':
    pw = pure_worlds(K)
    t0 = time.time(); res = []
    with Pool(10) as P:
        for r in P.imap_unordered(work, list(pw.items()), chunksize=4):
            res.append(r)
    h = collections.Counter(r[1] for r in res)
    splits = sum(r[2][0] for r in res if r[2])
    print('L%d pure worlds: %d; proved in M_%d with split depth: %s; total split nodes %d; %.0fs' % (K, len(res), K - 1, dict(h), splits, time.time() - t0))
    for r in res:
        if r[1] is None: print('  OPEN', r[4], r[5])
    pickle.dump(res, open('out_pure_L%d%s.pkl' % (K, '_ore' if ORE else ''), 'wb'))
