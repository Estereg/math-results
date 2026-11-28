#!/usr/bin/env python3
"""End-to-end semantic test of the REDUCTION (independent of the symbolic prover).
Random concrete instances: graph F with min degree >= n/2, non-edge uv, Hamiltonian path P of F+uv through uv,
a backbite P -> P' at the first vertex (keeping uv), an exit E1 of P and an exit E2 of P'.
Checks: (a) every such P has an exit; exits are Hamiltonian paths of F;
        (b) the exits of P' computed in the given orientation (roles of u,v swapped when v precedes u) coincide with
            the exits computed from the definition in the canonical orientation (mirror invariance);
        (c) the instance is covered: the lemma class and shape variant computed from the positions exist in the list,
            and the concrete instance is a model of that variant's world with X = E1, X' = E2;
        (d) if the certificate of that variant is available (certs/), it is replayed on the concrete instance:
            this produces an explicit sequence of backbites of F from E1 to E2.
usage: coverage_test.py [ninstances] [seed] [nmin] [nmax]"""
import sys, random, os
from itertools import combinations
from gen_lemmas import classes, build, Impossible
from cert import match_models, replay, ReplayError, is_path
from verify import load_pickle

def exits_canonical(adj, P, u, v):
    """definition in the text: orientation with u before v"""
    n = len(P)
    if P.index(u) > P.index(v): P = P[::-1]
    m = P.index(u) + 1          # u = p_m (1-based), v = p_{m+1}
    assert P[m] == v
    out = {}
    for c in range(0, n + 1):
        if c == m: continue
        if c < m:
            if P[c] in adj[v] and (c == 0 or P[c - 1] in adj[u]):
                out[c] = P[:c] + P[c:m][::-1] + P[m:]
        else:
            if P[c - 1] in adj[u] and (c == n or P[c] in adj[v]):
                out[c] = P[:m] + P[m:c][::-1] + P[c:]
    return out

def exits_given(adj, P, epos):
    """generator formula in the given orientation: uu = P[epos-1], vv = P[epos] (either may be u)"""
    n = len(P); uu = P[epos - 1]; vv = P[epos]; out = {}
    for c in range(0, n + 1):
        if c == epos: continue
        if c < epos:
            if P[c] in adj[vv] and (c == 0 or P[c - 1] in adj[uu]):
                out[c] = P[:c] + P[c:epos][::-1] + P[epos:]
        else:
            if P[c - 1] in adj[uu] and (c == n or P[c] in adj[vv]):
                out[c] = P[:epos] + P[epos:c][::-1] + P[c:]
    return out

def canon(p): return tuple(p) if p[0] < p[-1] else tuple(p[::-1])

CERT = {}
CERTDIR = 'certs'
def cert_for(ci):
    if ci not in CERT:
        fn = CERTDIR + '/class_%02d.pkl.gz' % ci
        CERT[ci] = load_pickle(fn)[1] if os.path.exists(fn) else None
    return CERT[ci]

def main(ninst, seed, nmin=5, nmax=13):
    rng = random.Random(seed)
    cl = classes(); clidx = {c: i for i, c in enumerate(cl)}
    from gen_lemmas import build as gbuild
    stats = {'instances': 0, 'pairs': 0, 'replayed': 0, 'nocert': 0, 'go': 0, 'goal': 0}
    classes_hit = set(); variants_hit = set()
    while stats['instances'] < ninst:
        n = rng.randint(nmin, nmax)
        P = list(range(n)); rng.shuffle(P)
        m = rng.randint(1, n - 1); u, v = P[m - 1], P[m]
        adj = [set() for _ in range(n)]
        def add(a, b): adj[a].add(b); adj[b].add(a)
        for i in range(n - 1):
            if i != m - 1: add(P[i], P[i + 1])
        p = rng.choice([0, 0, 0.1, 0.3, 0.5])
        for a, b in combinations(range(n), 2):
            if {a, b} != {u, v} and rng.random() < p: add(a, b)
        ok = True
        for x in range(n):
            cand = [y for y in range(n) if y != x and y not in adj[x] and {x, y} != {u, v}]
            rng.shuffle(cand)
            while 2 * len(adj[x]) < n:
                if not cand: ok = False; break
                add(x, cand.pop())
        if not ok: continue
        stats['instances'] += 1
        ex = exits_given(adj, P, m)
        exc = exits_canonical(adj, P, u, v)
        assert ex, 'P has no exit'
        assert {canon(q) for q in ex.values()} == {canon(q) for q in exc.values()}
        for q in ex.values(): assert is_path(adj, q) and sorted(q) == list(range(n))
        a = P[0]
        for j in range(1, n):
            if j == m or P[j] not in adj[a]: continue
            P2 = P[:j][::-1] + P[j:]
            e2 = m if j < m else j - m
            assert {P2[e2 - 1], P2[e2]} == {u, v}
            ex2 = exits_given(adj, P2, e2)
            exc2 = exits_canonical(adj, P2, u, v)
            assert ex2 and {canon(q) for q in ex2.values()} == {canon(q) for q in exc2.values()}
            for c1, E1 in ex.items():
                for c2, E2 in ex2.items():
                    marks = {m, j}
                    if 0 < c1 < n: marks.add(c1)
                    if 0 < c2 < j: marks.add(j - c2)
                    elif j < c2 < n: marks.add(c2)
                    bs = sorted(marks); k = len(bs) + 1
                    pos = {b: i + 1 for i, b in enumerate(bs)}; pos[0] = 0; pos[n] = k
                    cw = pos[j]
                    if c2 == 0: c2i = 0
                    elif c2 < j: c2i = cw - pos[j - c2]
                    elif c2 == j: c2i = cw
                    else: c2i = pos[c2]
                    cls = (k, pos[m], cw, pos[c1], c2i)
                    assert cls in clidx, cls
                    from gen_lemmas import variants
                    # shape of each piece
                    used = gbuild(*cls, None, dry=True)
                    bounds = [0] + bs + [n]; st = []
                    for t in range(k):
                        ln = bounds[t + 1] - bounds[t]
                        f = (t, 'F') in used; l = (t, 'L') in used
                        if f and l: st.append('X' if ln == 1 else 'FL' if ln == 2 else 'FSL')
                        elif f: st.append('F' if ln == 1 else 'FS')
                        elif l: st.append('L' if ln == 1 else 'SL')
                        else: st.append('S')
                    st = tuple(st)
                    w = gbuild(*cls, st)          # must not be Impossible
                    ms = match_models(w, adj, E1, E2)
                    assert ms, ('variant world not satisfied', cls, st)
                    stats['pairs'] += 1; classes_hit.add(cls); variants_hit.add((cls, st))
                    store = cert_for(clidx[cls])
                    if store is None: stats['nocert'] += 1; continue
                    tr = store.get(st)
                    if tr is None:
                        # the same world may have been stored under another (equivalent) state tuple
                        tr = next((t_ for t_ in store.values() if t_[1] == w), None)
                    assert tr is not None and tr[1] == w, ('no certificate', cls, st)
                    s = {'go': 0, 'goal': 0}
                    replay(tr, ms[0], E1, E2, s)
                    stats['replayed'] += 1; stats['go'] += s['go']; stats['goal'] += s['goal']
    print(stats, 'classes hit: %d / %d, variants hit: %d' % (len(classes_hit), len(cl), len(variants_hit)))
    return variants_hit

if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 200, int(sys.argv[2]) if len(sys.argv) > 2 else 1,
         int(sys.argv[3]) if len(sys.argv) > 3 else 5, int(sys.argv[4]) if len(sys.argv) > 4 else 13)
