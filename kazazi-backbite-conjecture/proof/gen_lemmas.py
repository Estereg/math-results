#!/usr/bin/env python3
"""Generates and proves the finite list of local lemmas needed for the edge-deletion step.

Setting: F graph with min degree >= n/2, u,v non-adjacent in F, e = uv, J = F + e.
A Hamiltonian path P of J through e is written P = (K_1,...,K_k) (nonempty pieces, piece boundaries 0..k),
with u = last vertex before boundary `e`, v = first vertex after it.

exit(P, c)  for a boundary c != e:
   c < e : needs v ~ after(c) and (c = 0 or u ~ before(c));  E = P[0:c] + rev(P[c:e]) + P[e:]
   c > e : needs u ~ before(c) and (c = k or v ~ after(c));  E = P[0:e] + rev(P[e:c]) + P[c:]
   E is a Hamiltonian path of F.
move: a = first vertex of P, w = after(cw) with a ~ w, cw != e:  P' = rev(P[0:cw]) + P[cw:]  (still through e).

Lemma class (k, e, cw, c1, c2): the exit E1 = exit(P, c1) and the exit E2 = exit(P', c2) are backbite-equivalent in F.
Every internal boundary of P must be marked by e, cw, c1 or (the pull-back of) c2, so k <= 5.
For each class all "shape variants" are enumerated: a piece whose two end vertices are both referred to is
a single vertex, two vertices, or first+segment+last; etc.
"""
import sys, time
from itertools import product
from prover import B
from prover2 import Prover2

def rev(seq):
    return [(i, -d) for (i, d) in reversed(seq)]

class Impossible(Exception): pass

def build(k, e, cw, c1, c2, states, dry=False):
    """states[j] for piece j (0-based): one of 'S','F','FS','L','SL','X','FL','FSL'  (F=first named, L=last named, S=segment, X=single vertex)
       dry=True: every piece is FSL and we only record which ports are used."""
    kinds = {}
    nid = [0]
    def new(kind):
        i = nid[0]; nid[0] += 1; kinds[i] = kind; return i
    P = []; bidx = [0]
    first = {}; last = {}
    for j in range(k):
        st = 'FSL' if dry else states[j]
        if st == 'X':
            x = new('v'); P.append((x, 1)); first[j] = last[j] = x
        else:
            if 'F' in st:
                f = new('v'); P.append((f, 1)); first[j] = f
            if 'S' in st:
                s = new('s'); P.append((s, 1))
            if 'L' in st:
                l = new('v'); P.append((l, 1)); last[j] = l
        bidx.append(len(P))
    used = set()
    def before(seq, pieces, b):
        # pieces: list of (piece index, reversed?) describing seq; b = boundary index
        j, r = pieces[b - 1]
        used.add((j, 'F' if r else 'L'))
        d = first if r else last
        if j not in d: raise KeyError((j, r))
        return d[j]
    def after(seq, pieces, b):
        j, r = pieces[b]
        used.add((j, 'L' if r else 'F'))
        d = last if r else first
        if j not in d: raise KeyError((j, r))
        return d[j]
    def piece_items(j, r):
        seq = P[bidx[j]:bidx[j + 1]]
        return rev(seq) if r else list(seq)
    def flat(pieces):
        out = []
        for (j, r) in pieces: out += piece_items(j, r)
        return out
    def exit_(pieces, epos, c):
        K = len(pieces)
        uu = before(None, pieces, epos); vv = after(None, pieces, epos)
        conds = []
        if c < epos:
            conds.append((vv, after(None, pieces, c)))
            if c > 0: conds.append((uu, before(None, pieces, c)))
            newp = pieces[:c] + [(j, not r) for (j, r) in reversed(pieces[c:epos])] + pieces[epos:]
        else:
            conds.append((uu, before(None, pieces, c)))
            if c < K: conds.append((vv, after(None, pieces, c)))
            newp = pieces[:epos] + [(j, not r) for (j, r) in reversed(pieces[epos:c])] + pieces[c:]
        return newp, conds, uu, vv
    Pp = [(j, False) for j in range(k)]
    u = before(None, Pp, e); v = after(None, Pp, e)
    a = after(None, Pp, 0); w = after(None, Pp, cw)
    P2 = [(j, True) for j in reversed(range(cw))] + [(j, False) for j in range(cw, k)]
    e2 = e if cw < e else cw - e
    E1p, cond1, _, _ = exit_(Pp, e, c1)
    E2p, cond2, u2, v2 = exit_(P2, e2, c2)
    if dry: return used
    edges = [(a, w)] + cond1 + cond2
    # consecutive named vertices of P other than (u,v)
    for t in range(len(P) - 1):
        x, y = P[t][0], P[t + 1][0]
        if kinds[x] == 'v' and kinds[y] == 'v' and not (x == u and y == v): edges.append((x, y))
    E = set()
    for (x, y) in edges:
        if x == y: raise Impossible()
        E.add((min(x, y), max(x, y)))
    NE = {(min(u, v), max(u, v))}
    if E & NE: raise Impossible()
    E1 = flat(E1p); E2 = flat(E2p)
    # orient segments as in E1
    flip = {i: d for (i, d) in E1}
    X = [(i, 1) for (i, d) in E1]
    Xp = [(i, d * flip[i]) for (i, d) in E2]
    b = B(kinds, X, Xp, E, NE)
    cn = b.canon()
    if cn is None: raise Impossible()
    return cn[0]

def classes():
    out = []
    for k in range(3, 6):
        for e in range(1, k):
            for cw in range(1, k):
                if cw == e: continue
                e2 = e if cw < e else cw - e
                for c1 in range(0, k + 1):
                    if c1 == e: continue
                    for c2 in range(0, k + 1):
                        if c2 == e2: continue
                        marked = {e, cw}
                        if 0 < c1 < k: marked.add(c1)
                        if c2 < cw: marked.add(cw - c2)
                        elif c2 > cw and c2 < k: marked.add(c2)
                        if all(b in marked for b in range(1, k)):
                            out.append((k, e, cw, c1, c2))
    return out

def variants(cls):
    k, e, cw, c1, c2 = cls
    used = build(k, e, cw, c1, c2, None, dry=True)
    opts = []
    for j in range(k):
        f = (j, 'F') in used; l = (j, 'L') in used
        if f and l: opts.append(['X', 'FL', 'FSL'])
        elif f: opts.append(['F', 'FS'])
        elif l: opts.append(['L', 'SL'])
        else: opts.append(['S'])
    return product(*opts)

if __name__ == '__main__':
    mod = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    res = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    maxdepth = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    maxunres = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    cl = classes()
    print('classes:', len(cl)); sys.stdout.flush()
    tot = 0; nfail = 0; hist = {}
    for ci, cls in enumerate(cl):
        if ci % mod != res: continue
        t0 = time.time(); nv = 0; fails = []; dh = {}
        seen = set()
        for st in variants(cls):
            try:
                w = build(*cls, st)
            except Impossible:
                continue
            if w in seen: continue
            seen.add(w)
            nv += 1
            P = Prover2(maxunres=maxunres)
            got = None
            for d in range(maxdepth + 1):
                if P.prove(w, d): got = d; break
            dh[got] = dh.get(got, 0) + 1
            hist[got] = hist.get(got, 0) + 1
            if got is None: fails.append(st)
        tot += nv; nfail += len(fails)
        print('class %d %s: variants=%d depths=%s fails=%d %s  (%.1fs)' % (ci, cls, nv, dict(sorted(dh.items(), key=lambda t: (t[0] is None, t[0]))), len(fails), [''.join(x + '.' for x in f) for f in fails[:4]], time.time() - t0))
        sys.stdout.flush()
    print('TOTAL variants=%d fails=%d hist=%s' % (tot, nfail, hist))
