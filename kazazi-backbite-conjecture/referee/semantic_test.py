"""Semantic (concrete-graph) tests of the referee's checker, so that its
acceptance of the certificates does not rest only on symbolic reasoning.

For random nodes of the certificates and random concrete models of the node's
world (random segment lengths, random graph with delta >= n/2 containing the
required edges and avoiding the required non-edges):

 (S1) split exhaustiveness of checker.my_children: for the split (Y,c,c') of the
      certificate AND for a random split (random arrangement Y, random c, c'),
      the concrete model must be a model of at least one generated child
      (brute-force matching of the refined items to the concrete path).
 (S2) the same for the children actually listed in the certificate.
 (S3) goal nodes: every step of both chains, concretised, is a genuine backbite
      of the concrete graph, or the two paths are the same Hamiltonian cycle
      minus an edge, or equal; and the chains end in the same concrete path.

usage: python3 semantic_test.py NSAMPLES [seed]
"""
import json, os, random, sys
from itertools import combinations
import checker as C


def compositions(total, parts):
    if parts == 0:
        if total == 0:
            yield []
        return
    if parts == 1:
        yield [total]
        return
    for x in range(total + 1):
        for rest in compositions(total - x, parts - 1):
            yield [x] + rest


def conc(seq, runs):
    out = []
    for i, d in seq:
        out += runs[i] if d == 1 else runs[i][::-1]
    return out


def random_model(w, rng, maxseg=4):
    """concrete model of World w, or None if the random lengths are inconsistent."""
    r = len(w.kinds)
    runs = []; n = 0
    for k in w.kinds:
        ln = 1 if k == 'v' else rng.randint(1, maxseg)
        runs.append(list(range(n, n + ln))); n += ln
    X = conc(w.X, runs); Xp = conc(w.Xp, runs)
    adj = [set() for _ in range(n)]
    forb = {frozenset((runs[a][0], runs[b][0])) for a, b in w.NE}
    def add(a, b):
        if a == b or frozenset((a, b)) in forb:
            return False
        adj[a].add(b); adj[b].add(a); return True
    for seq in (X, Xp):
        for a, b in zip(seq, seq[1:]):
            if not add(a, b):
                return None
    for a, b in w.E:
        if not add(runs[a][0], runs[b][0]):
            return None
    # complete to min degree >= n/2 with random edges at deficient vertices
    guard = 0
    while True:
        low = [x for x in range(n) if 2 * len(adj[x]) < n]
        if not low:
            break
        x = rng.choice(low)
        cand = [y for y in range(n) if y != x and y not in adj[x] and frozenset((x, y)) not in forb]
        if not cand:
            return None
        add(x, rng.choice(cand))
        guard += 1
        if guard > 10000:
            return None
    return adj, runs, X, Xp


def is_model(child, adj, X, Xp):
    """is the concrete (adj, X, X') a model of the canonical World child (brute force)?"""
    n = len(X); r = len(child.kinds)
    segs = [i for i in range(r) if child.kinds[i] == 's']
    extra = n - r
    if extra < 0 or (not segs and extra != 0):
        return False
    for comp in compositions(extra, len(segs)):
        ln = [1] * r
        for s, x in zip(segs, comp):
            ln[s] = 1 + x
        runs = []; pos = 0
        for i in range(r):
            runs.append(X[pos:pos + ln[i]]); pos += ln[i]
        if conc(child.Xp, runs) != Xp:
            continue
        if any(runs[b][0] not in adj[runs[a][0]] for a, b in child.E):
            continue
        if any(runs[b][0] in adj[runs[a][0]] for a, b in child.NE):
            continue
        return True
    return False


def backbite_related(adj, p, q):
    n = len(p)
    for pp in (p, p[::-1]):
        for qq in (q, q[::-1]):
            if pp == qq:
                return True
            for k in range(2, n):                      # target pp[k], 1-based index k+1 >= 3
                if pp[k] in adj[pp[0]] and pp[:k][::-1] + pp[k:] == qq:
                    return True
            if pp[-1] in adj[pp[0]]:                   # rotation of the Hamiltonian cycle pp + (ends)
                for k in range(1, n):
                    if pp[k:] + pp[:k] == qq:
                        return True
    return False


def main():
    nsamp = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    files = sorted(f for f in os.listdir('certs_json') if f.endswith('.json'))
    cnt = dict(go=0, goal=0, random_splits=0, models=0, skipped=0, steps=0)
    cache = {}
    while cnt['go'] + cnt['goal'] < nsamp:
        fn = rng.choice(files)
        if fn not in cache:
            if len(cache) > 6:
                cache.clear()
            cache[fn] = json.load(open(os.path.join('certs_json', fn)))
        data = cache[fn]
        nodes = data['nodes']
        # go nodes are rare: pick them half of the time
        gos = [i for i, nd in enumerate(nodes) if nd['t'] == 'go']
        i = rng.choice(gos) if (gos and rng.random() < 0.5) else rng.randrange(len(nodes))
        nd = nodes[i]
        w = C.load_world(nd['w'])
        mdl = random_model(w, rng)
        if mdl is None:
            cnt['skipped'] += 1
            continue
        adj, runs, X, Xp = mdl
        n = len(X)
        assert all(2 * len(a) >= n for a in adj)
        cnt['models'] += 1
        if nd['t'] == 'goal':
            cx = [C.norm_arr([tuple(x) for x in p], w.kinds) for p in nd['cx']]
            cxp = [C.norm_arr([tuple(x) for x in p], w.kinds) for p in nd['cxp']]
            assert conc(cx[0], runs) == X and conc(cxp[0], runs) == Xp
            for chain in (cx, cxp):
                for s, t in zip(chain, chain[1:]):
                    cnt['steps'] += 1
                    assert backbite_related(adj, conc(s, runs), conc(t, runs)), ('S3 FAIL', fn, i)
            a, b = conc(cx[-1], runs), conc(cxp[-1], runs)
            assert a == b or a == b[::-1], ('S3 FAIL end', fn, i)
            cnt['goal'] += 1
        else:
            splits = [(C.norm_arr([tuple(x) for x in nd['Y']], w.kinds), nd['c'], nd['c2'], True)]
            # a random split
            r = len(w.kinds)
            perm = list(range(r)); rng.shuffle(perm)
            Y = tuple((it, rng.choice((1, -1)) if w.kinds[it] == 's' else 1) for it in perm)
            pts = [it for it in range(r) if w.kinds[it] == 'v']
            c = rng.choice(pts + ['A']); c2 = rng.choice(pts + ['B'])
            splits.append((Y, c, c2, False))
            for Y, c, c2, from_cert in splits:
                kids = [Lg.canon() for _, Lg in C.my_children(w, Y, c, c2)]
                ok = any((not m.contradictory()) and is_model(m, adj, X, Xp) for m in kids)
                assert ok, ('S1 FAIL: no generated child is satisfied', fn, i, Y, c, c2)
                if from_cert:
                    ch = [C.load_world(nodes[j]['w']) for _, j in nd['ch']]
                    # the certificate's Xp may be stored reversed
                    Xpr = Xp[::-1]
                    ok2 = any(is_model(m, adj, X, Xp) or is_model(m, adj, X, Xpr) for m in ch)
                    assert ok2, ('S2 FAIL: no listed child is satisfied', fn, i)
                else:
                    cnt['random_splits'] += 1
            cnt['go'] += 1
    print('semantic test passed:', cnt)


if __name__ == '__main__':
    main()
