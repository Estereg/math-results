#!/usr/bin/env python3
"""Negative controls for calc.py / thmC_check.py: (1) drop one child of a split, (2) run the Dirac certificates
in Ore mode, (3) give Lemma 1 a wrong pair (swap c and c'), (4) shorten a leaf chain, (5) check L3 leaves at level 1."""
import sys, collections, random
sys.path.insert(0, '.')
import safeload, calc
from thmC_check import walk

def run(data, k, ore):
    st = collections.Counter(); st['maxstep'] = 0
    try:
        for r in data: walk(r[3], k, ore, st, set(), set())
        return 'accepted'
    except calc.SplitError as e:
        return 'rejected'

def splits(t, out):
    if t[0] == 'go':
        out.append(t)
        for _, ch in t[5]: splits(ch, out)
    return out

rng = random.Random(3)
for K in (2, 3):
    data = safeload.load('../out_pure_L%d.pkl' % K)
    gos = [(ri, g) for ri, r in enumerate(data) for g in splits(r[3], [])]
    res = collections.Counter()
    for (ri, g) in gos:
        # (1) drop each child whose world is used by some case (try first child)
        for drop in range(len(g[5])):
            g2 = g[:5] + ([c for t, c in enumerate(g[5]) if t != drop],)
            sub = [(None, None, None, g2)]
            res['drop child: ' + run(sub, K - 1, False)] += 1
        # (3) swap c, c'
        if g[3] not in ('A',) and g[4] not in ('B',) and g[3] != g[4]:
            g3 = g[:3] + (g[4], g[3]) + g[5:]
            res['swap c,c\': ' + run([(None, None, None, g3)], K - 1, False)] += 1
    print('L%d' % K, dict(res))
    print('L%d Dirac certificate checked in Ore mode:' % K, run(data, K - 1, True))
    # (4)/(5) leaves
    leaves = []
    def coll(t):
        if t[0] == 'leaf': leaves.append(t)
        else:
            for _, ch in t[5]: coll(ch)
    for r in data: coll(r[3])
    bad = collections.Counter()
    for lf in leaves:
        if len(lf[2]) >= 3:
            ch = lf[2][:1] + lf[2][2:]
            try: calc.check_leaf(lf[1], ch, K - 1); bad['skip-one accepted'] += 1
            except calc.SplitError: bad['skip-one rejected'] += 1
    print('L%d leaves with one arrangement removed:' % K, dict(bad))
data = safeload.load('../out_pure_L3.pkl')
print('L3 leaves checked at level 1 (should be rejected):', run(data, 1, False))
