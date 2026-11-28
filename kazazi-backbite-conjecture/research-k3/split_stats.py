#!/usr/bin/env python3
"""Which pure L2 / L3 worlds need Lemma 1, and what kind of split is used."""
import pickle, collections, sys
from common import pattern, pstr, show
def walk(t, out, seen):
    if id(t) in seen: return
    seen.add(id(t))
    if t[0] == 'leaf': return
    _, w, Y, c, c2, ch = t
    kinds = w[0]
    f, l = Y[0][0], Y[-1][0]
    X = tuple((i, 1) for i in range(len(kinds)))
    def fx(p): return tuple((i, d if kinds[i] == 's' else 1) for i, d in p)
    def rv(p): return tuple((i, -d if kinds[i] == 's' else 1) for i, d in reversed(p))
    yt = 'X' if fx(Y) in (fx(X), fx(rv(X))) else ("X'" if fx(Y) in (fx(w[1]), fx(rv(w[1]))) else 'other')
    ends = (c in ('A', f)) and (c2 in ('B', l))
    kind = 'ends' if ends else ("c=c'" if c == c2 else 'other')
    out.append((yt, kind, len(ch)))
    for _, s in ch: walk(s, out, seen)
for k in (2, 3):
    for sfx in ('', '_ore'):
        res = pickle.load(open('out_pure_L%d%s.pkl' % (k, sfx), 'rb'))
        pats = collections.Counter(); kinds = collections.Counter(); ws = 0
        for (cw, d, size, cert, seq, shapes) in res:
            if d:
                ws += 1
                pats[(seq)] += 1
                out = []; walk(cert, out, set())
                for o in out: kinds[o[:2]] += 1
        print('L%d%s: worlds needing splits %d, block patterns among them %d; split types (Y, pair):' % (k, sfx, ws, len(pats)), dict(kinds))
        if '-v' in sys.argv:
            for p, c in pats.most_common(): print('    ', p, c)
