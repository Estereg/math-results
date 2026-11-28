#!/usr/bin/env python3
"""Check the Theorem C certificates out_pure_L{2,3}{,_ore}.pkl with calc.py (own split enumeration, own leaf rule)
and check that their roots cover every (L_k) instance (own pure-world coverage, vertex level)."""
import sys, collections, itertools
sys.path.insert(0, '.')
import safeload, calc
from calc import nrm

def walk(t, k, ore, st, onpath, done):
    if id(t) in onpath: raise calc.SplitError('cycle')
    if id(t) in done: return
    if t[0] == 'leaf':
        steps = calc.check_leaf(t[1], t[2], k); st['leaves'] += 1; st['leafsteps'] += len(steps)
        st['maxstep'] = max([st['maxstep']] + steps); done.add(id(t)); return
    if t[0] != 'go': raise calc.SplitError('bad node')
    _, w, Y, c, c2, children = t
    kinds = w[0]
    if not calc.is_arr(len(kinds), Y): raise calc.SplitError('Y')
    if c != 'A' and kinds[c] != 'v': raise calc.SplitError('c')
    if c2 != 'B' and kinds[c2] != 'v': raise calc.SplitError('c2')
    kids = [ch for (_, ch) in children]
    kw = [ch[1] for ch in kids]
    for case in calc.cases(w, Y, c, c2, ore):
        st['cases'] += 1
        if case[2] & case[3]: st['contradictory'] += 1; continue
        if not any(calc.implied(case, x) for x in kw):
            raise calc.SplitError('uncovered case %s\n in world %s Y=%s c=%s c2=%s' % (case, w, Y, c, c2))
    st['splits'] += 1
    onpath.add(id(t))
    for ch in kids: walk(ch, k, ore, st, onpath, done)
    onpath.discard(id(t)); done.add(id(t))

# ------------------------------------------------------------------ coverage of (L_k) instances by the roots
def my_world(X, Xp):
    """X, Xp: vertex lists (a pair of Hamiltonian paths of the complete graph). Items: a vertex is a point iff it
    is an endpoint of an edge of X not in Xp or of an edge of Xp not in X; maximal runs of other consecutive
    vertices of X are segments.  Facts: none beyond the paths themselves (closure)."""
    EX = {frozenset(e) for e in zip(X, X[1:])}; EP = {frozenset(e) for e in zip(Xp, Xp[1:])}
    named = set().union(*(EX ^ EP)) if EX ^ EP else set()
    items = []; cur = []
    for x in X:
        if x in named:
            if cur: items.append(('s', cur)); cur = []
            items.append(('v', [x]))
        else:
            cur.append(x)
    if cur: items.append(('s', cur))
    # unnamed runs must not cross a broken X edge (they cannot: its endpoints are named)
    of = {}
    for t, (kd, vs) in enumerate(items):
        for p, x in enumerate(vs): of[x] = (t, p)
    kinds = tuple(kd for kd, _ in items)
    out = []; i = 0
    while i < len(Xp):
        t, p = of[Xp[i]]; kd, vs = items[t]
        if kd == 'v': out.append((t, 1)); i += 1; continue
        L = len(vs)
        if Xp[i:i + L] == vs: out.append((t, 1)); i += L
        elif Xp[i:i + L] == vs[::-1]: out.append((t, -1)); i += L
        else: raise AssertionError('segment cut')
    # a segment of length 1 is a model of both signs (REVIEW2 R3): return every sign choice
    amb = [p for p, (t, d) in enumerate(out) if kinds[t] == 's' and len(items[t][1]) == 1]
    res = []
    for sg in itertools.product((1, -1), repeat=len(amb)):
        o = list(out)
        for p, g in zip(amb, sg): o[p] = (o[p][0], g)
        o = tuple(o)
        res.append((kinds, o, frozenset(calc.closure(kinds, o, set())), frozenset()))
    return res

def key(world):
    kinds, Xp = world[0], world[1]
    return (tuple(kinds), min(calc.fix(kinds, Xp), calc.rev(kinds, Xp)))

def coverage(k, roots):
    idx = collections.defaultdict(list)
    for r in roots: idx[key(r)].append(r)
    st = collections.Counter()
    for nblocks_len in itertools.product((1, 2, 3, 4), repeat=k + 1):
        n = sum(nblocks_len); X = list(range(n))
        bl = []; s = 0
        for L in nblocks_len: bl.append(X[s:s + L]); s += L
        for perm in itertools.permutations(range(k + 1)):
            for sg in itertools.product((1, -1), repeat=k + 1):
                Xp = []
                for b, g in zip(perm, sg): Xp += bl[b] if g == 1 else bl[b][::-1]
                EX = {frozenset(e) for e in zip(X, X[1:])}; EP = {frozenset(e) for e in zip(Xp, Xp[1:])}
                if len(EX - EP) != k: continue
                st['instances'] += 1
                ok = False
                for (A, B) in ((X, Xp), (X[::-1], Xp), (Xp, X), (Xp[::-1], X)):
                    lab = {x: p for p, x in enumerate(A)}
                    for w in my_world(list(range(n)), [lab[x] for x in B]):
                        if any(calc.implied(w, r) for r in idx[key(w)]): ok = True; break
                    if ok: break
                st['covered' if ok else 'UNCOVERED'] += 1
    return dict(st)

if __name__ == '__main__':
    for sfx, ore in (('', False), ('_ore', True)):
        for K in (2, 3):
            data = safeload.load('../out_pure_L%d%s.pkl' % (K, sfx))
            st = collections.Counter(); st['maxstep'] = 0
            done = set()
            roots = []
            for r in data:
                cert = r[3]
                if cert is None: raise SystemExit('open root')
                roots.append(cert[1])
                walk(cert, K - 1, ore, st, set(), done)
            print('L%d%s: %d roots; derivations OK:' % (K, sfx, len(roots)), dict(st))
            print('   coverage of all (L%d) instances with block lengths 1..4:' % K, coverage(K, roots))
