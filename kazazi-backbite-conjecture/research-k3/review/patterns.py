#!/usr/bin/env python3
"""Task 5 data: block patterns of the pure roots that need Lemma 1, split counts and depths (own code)."""
import sys, collections, itertools
sys.path.insert(0, '.')
import safeload

def concrete(world):
    """instantiate every segment with 2 vertices: vertex lists X, Xp"""
    kinds, Xp = world[0], world[1]
    runs = {}; v = 0
    for i, kd in enumerate(kinds):
        L = 1 if kd == 'v' else 2
        runs[i] = list(range(v, v + L)); v += L
    X = [x for i in range(len(kinds)) for x in runs[i]]
    Z = []
    for i, d in Xp: Z += runs[i] if (d == 1 or kinds[i] == 'v') else runs[i][::-1]
    return X, Z

def block_pattern(X, Z):
    EZ = {frozenset(e) for e in zip(Z, Z[1:])}
    bl = [[X[0]]]
    for a, b in zip(X, X[1:]):
        if frozenset((a, b)) in EZ: bl[-1].append(b)
        else: bl.append([b])
    of = {x: t for t, B in enumerate(bl) for x in B}
    seq = []; i = 0
    while i < len(Z):
        t = of[Z[i]]; B = bl[t]
        if len(B) == 1: seq.append((t, 0)); i += 1
        elif Z[i:i + len(B)] == B: seq.append((t, 1)); i += len(B)
        else: assert Z[i:i + len(B)] == B[::-1]; seq.append((t, -1)); i += len(B)
    return len(bl), seq

def canon(nb, seq):
    """up to reversal of X, of X', exchange; single-vertex blocks unsigned (0)"""
    def rv(s): return [(b, -g) for b, g in reversed(s)]
    A = [(b, 1 if g != 0 else 0) for b, g in sorted(seq)]   # X itself as a signed seq of blocks
    A = [(b, 0 if any(bb == b and gg == 0 for bb, gg in seq) else 1) for b in range(nb)]
    best = None
    for P, Q in ((A, seq), (seq, A)):
        for PP in (P, rv(P)):
            for QQ in (Q, rv(Q)):
                lab = {b: p for p, (b, g) in enumerate(PP)}; fl = {b: (g if g else 1) for b, g in PP}
                c = tuple((lab[b], g * fl[b]) for b, g in QQ)
                if best is None or c < best: best = c
    return best

def fmt(c):
    L = 'ABCDEFG'
    return '(' + ','.join(L[b] + ("ᴿ" if g == -1 else ("·" if g == 0 else '')) for b, g in c) + ')'

def tree_stats(t):
    seen = set(); splits = 0
    def d(t):
        nonlocal splits
        if t[0] == 'leaf': return 0
        if id(t) not in seen: seen.add(id(t)); splits += 1
        return 1 + max(d(ch) for _, ch in t[5])
    dep = d(t)
    return dep, splits

for sfx in ('', '_ore'):
    for K in (2, 3):
        data = safeload.load('../out_pure_L%d%s.pkl' % (K, sfx))
        pats = collections.Counter(); depths = collections.Counter(); tot = 0
        for r in data:
            t = r[3]; dep, sp = tree_stats(t); depths[dep] += 1; tot += sp
            if dep > 0:
                X, Z = concrete(t[1]); nb, seq = block_pattern(X, Z)
                assert nb == K + 1
                pats[fmt(canon(nb, seq))] += 1
        print('L%d%s: depth histogram %s, split nodes %d, roots needing Lemma 1 %d' % (K, sfx, dict(sorted(depths.items())), tot, sum(pats.values())))
        for p, c in pats.most_common(): print('    ', p, c)
