#!/usr/bin/env python3
"""How many pure L2 / L3 worlds are covered by a shape-independent block-level chain; the rest need
item-level (split-free) chains or Lemma-1 splits."""
import pickle, collections, itertools
from pure import pure_worlds
from block_level import test
from common import canon_pair
for k in (2, 3):
    t = k + 1
    res = {r[0]: r for r in pickle.load(open('out_pure_L%d.pkl' % k, 'rb'))}
    memo = {}
    def block_ok(seq):
        key = canon_pair([(b, 1) for b in range(t)], list(seq))
        if key not in memo: memo[key] = test(t, seq, k - 1)[0] is not None
        return memo[key]
    cnt = collections.Counter()
    for cw, (w, seq, shapes) in pure_worlds(k).items():
        # sign lifts: blocks of shape X have no orientation
        free = [b for b in range(t) if shapes[b] == 'X']
        pos = {b: p for p, (b, s) in enumerate(seq)}
        ok = False
        for flips in itertools.product((1, -1), repeat=len(free)):
            s2 = list(seq)
            for b, f in zip(free, flips):
                p = pos[b]; s2[p] = (b, s2[p][1] * f)
            if block_ok(tuple(s2)): ok = True; break
        d = res[cw][1]
        cnt[('block-level chain' if ok else 'item-level chain' if d == 0 else 'needs Lemma 1')] += 1
    print('pure L%d worlds:' % k, dict(cnt))
