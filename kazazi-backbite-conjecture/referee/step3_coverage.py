"""STEP 3 coverage test of the referee's own reduction (worlds.py).

For concrete configurations (F,u,v,P,j,c1,c2) -- exhaustively on all graphs
read from stdin (graph6) -- compute the pieces, class and shape, build the
referee's world, instantiate it and check that
   * the class is one of the 84 classes, the shape is not a discarded one,
   * X  instantiates to E_{c1}(P)  (computed directly from the definition),
   * X' instantiates to E_{c2}(P') (computed directly from the definition, with
     P' put in canonical orientation and the exit taken there),
   * all pairs in E are edges of F and the pair in N is a non-edge,
   * X and X' are Hamiltonian paths of F.
Also records which worlds are hit.

usage: geng ... | python3 step3_coverage.py [maxconfigs_per_graph]
"""
import sys, random
from itertools import permutations
import worlds as W

CL = set(W.my_classes())
WORLDS = {(w['cls'], w['shape']) for w in W.all_worlds()}


def g6(line):
    s = line.strip()
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        x = ord(ch) - 63
        bits += [(x >> (5 - i)) & 1 for i in range(6)]
    adj = [set() for _ in range(n)]
    t = 0
    for j in range(1, n):
        for i in range(j):
            if bits[t]:
                adj[i].add(j); adj[j].add(i)
            t += 1
    return n, adj


def exits_direct(p, u, v, adj):
    """dict c -> E_c(p) for the sequence p (1-based formulas), (p_m,p_{m+1})=(u,v)."""
    n = len(p)
    m = next(i for i in range(1, n) if p[i - 1] == u and p[i] == v)
    P = lambda i: p[i - 1]
    res = {}
    for c in range(0, n + 1):
        if c == m:
            continue
        if c < m:
            if P(c + 1) in adj[v] and (c == 0 or P(c) in adj[u]):
                res[c] = [P(i) for i in range(1, c + 1)] + [P(i) for i in range(m, c, -1)] + [P(i) for i in range(m + 1, n + 1)]
        else:
            if P(c) in adj[u] and (c == n or P(c + 1) in adj[v]):
                res[c] = [P(i) for i in range(1, m + 1)] + [P(i) for i in range(c, m, -1)] + [P(i) for i in range(c + 1, n + 1)]
    return res, m


def ham_paths(n, adj):
    out = []
    def rec(path, used):
        if len(path) == n:
            out.append(tuple(path)); return
        for w in adj[path[-1]]:
            if w not in used:
                used.add(w); path.append(w); rec(path, used); path.pop(); used.discard(w)
    for s in range(n):
        rec([s], {s})
    return out


hit = set()
nconf = 0


def check_config(n, adj, u, v, p, j, c1, c2):
    """p canonical for (u,v); c2 is an exit index of the sequence P' w.r.t. the
    roles (ubar,vbar) = (p'_{m'},p'_{m'+1}) as in REPORT section 5."""
    global nconf
    ex1, m = exits_direct(p, u, v, adj)
    pp = list(reversed(p[:j - 1])) + list(p[j - 1:])
    if j <= m:
        ub, vb = u, v
    else:
        ub, vb = v, u
    ex2, mp = exits_direct(pp, ub, vb, adj)
    assert mp == (m if j <= m else j - 1 - m)
    assert c1 in ex1 and c2 in ex2
    # independent cross-check of the orientation remark: exits of canonical orientation
    if j > m + 1:
        exc, _ = exits_direct(pp[::-1], u, v, adj)
        assert sorted(tuple(x) for x in exc.values()) == sorted(tuple(x[::-1]) for x in ex2.values())
    # marked boundaries of P
    c2s = (j - 1 - c2) if c2 < j - 1 else (0 if c2 == j - 1 else c2)
    marks = sorted({b for b in (m, j - 1, c1, c2s) if 1 <= b <= n - 1})
    k = len(marks) + 1
    bidx = {b: i + 1 for i, b in enumerate(marks)}
    bidx[0] = 0; bidx[n] = k
    e, cw, c1i = bidx[m], bidx[j - 1], bidx[c1]
    # c2 as piece boundary of P'
    c2star_i = bidx[c2s]
    if c2 == j - 1:
        c2i = cw
    elif c2 < j - 1:
        c2i = cw - c2star_i
    else:
        c2i = c2star_i
    cls = (k, e, cw, c1i, c2i)
    assert cls in CL, ('class not in list', cls)
    assert W.c2_star(cw, c2i) == c2star_i
    bounds = [0] + marks + [n]
    pieces = {K: list(p[bounds[K - 1]:bounds[K]]) for K in range(1, k + 1)}
    ment = W.mentioned(cls)
    shape = tuple(W.piece_option_for_length((K, 'F') in ment, (K, 'L') in ment, len(pieces[K])) for K in range(1, k + 1))
    assert (cls, shape) in WORLDS, ('world missing', cls, shape)
    w = W.build_world(cls, shape)
    assert w is not None
    # instantiate items
    inst = {}
    for K in range(1, k + 1):
        lay = w['layout'][K]
        verts = pieces[K]
        kinds = [w['items'][i] for i, _ in lay]
        if kinds == ['P']:
            assert len(verts) == 1; chunks = [verts]
        elif kinds == ['P', 'P']:
            assert len(verts) == 2; chunks = [[verts[0]], [verts[1]]]
        elif kinds == ['P', 'S', 'P']:
            assert len(verts) >= 3; chunks = [[verts[0]], verts[1:-1], [verts[-1]]]
        elif kinds == ['P', 'S']:
            assert len(verts) >= 2; chunks = [[verts[0]], verts[1:]]
        elif kinds == ['S', 'P']:
            assert len(verts) >= 2; chunks = [verts[:-1], [verts[-1]]]
        else:
            assert kinds == ['S'] and len(verts) >= 1; chunks = [verts]
        for (i, d), ch in zip(lay, chunks):
            inst[i] = ch if d > 0 else ch[::-1]       # stored in X-direction
    X = [x for i in range(len(w['items'])) for x in inst[i]]
    Xp = [x for (i, d) in w['Xp'] for x in (inst[i] if d > 0 else inst[i][::-1])]
    assert X == ex1[c1], ('X mismatch', cls, shape)
    assert Xp == ex2[c2], ('Xp mismatch', cls, shape)
    for seq in (X, Xp):
        assert sorted(seq) == list(range(n))
        assert all(seq[i + 1] in adj[seq[i]] for i in range(n - 1))
    for pr in w['E'] | w['EP']:
        a, b = tuple(pr)
        assert inst[b][0] in adj[inst[a][0]], ('E/EP not an edge', cls, shape)
    for pr in w['N']:
        a, b = tuple(pr)
        assert {inst[a][0], inst[b][0]} == {u, v}
    hit.add((cls, shape))
    nconf += 1


def run_graph(n, adj, limit, rng):
    HP = None
    for u in range(n):
        for v in range(n):
            if u == v or v in adj[u]:
                continue
            adjJ = [set(a) for a in adj]
            adjJ[u].add(v); adjJ[v].add(u)
            paths = [p for p in ham_paths(n, adjJ) if any(p[i] == u and p[i + 1] == v for i in range(n - 1))]
            if limit and len(paths) > limit:
                paths = rng.sample(paths, limit)
            for p in paths:
                ex1, m = exits_direct(p, u, v, adj)
                for j in range(2, n + 1):
                    if j == m + 1 or p[j - 1] not in adj[p[0]]:
                        continue
                    pp = list(reversed(p[:j - 1])) + list(p[j - 1:])
                    ub, vb = (u, v) if j <= m else (v, u)
                    ex2, _ = exits_direct(pp, ub, vb, adj)
                    for c1 in ex1:
                        for c2 in ex2:
                            check_config(n, adj, u, v, p, j, c1, c2)


if __name__ == '__main__':
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    rng = random.Random(12345)
    ng = 0
    for line in sys.stdin:
        if line.strip():
            n, adj = g6(line)
            run_graph(n, adj, limit, rng)
            ng += 1
    print(f'graphs={ng} configurations_checked={nconf} distinct_worlds_hit={len(hit)} of {len(WORLDS)}; all assertions passed')
    cls_hit = {c for c, _ in hit}
    print(f'classes hit: {len(cls_hit)} of {len(CL)}')
