#!/usr/bin/env python3
"""Piece-level version of the reduction 'Key Lemma <= (L3)', written from the definitions of PROOF.md §2-§5.

Class (k; e, cw, c1, c2): P = (K_1..K_k) (pieces, boundaries 0..k), u = last(K_e), v = first(K_{e+1}),
move target w = first(K_{cw+1}), P' = (K_cw^R .. K_1^R, K_{cw+1} .. K_k); X = E_c1(P), X' = E_c2(P').
Every hypothesis is an adjacency between END vertices of pieces.  Treat each piece as a unit with two ports.
A piece-level arrangement is a signed permutation of the pieces whose junctions are known adjacencies.
If X and X' are joined by a chain of such arrangements, consecutive ones at junction distance <= 3, then (L3)
proves the class for EVERY shape at once (for a one-vertex piece the two ports coincide; this keeps known
junctions known and can only lower distances).
"""
import sys, itertools, collections, os, heapq
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'proof'))
from gen_lemmas import classes

def port_before(seq, b):      # port just before boundary b of a piece sequence
    j, r = seq[b - 1]; return (j, 'F' if r else 'L')
def port_after(seq, b):
    j, r = seq[b]; return (j, 'L' if r else 'F')

def exit_(seq, epos, c):
    K = len(seq)
    uu = port_before(seq, epos); vv = port_after(seq, epos)
    conds = []
    if c < epos:
        conds.append((vv, port_after(seq, c)))
        if c > 0: conds.append((uu, port_before(seq, c)))
        new = seq[:c] + [(j, not r) for (j, r) in reversed(seq[c:epos])] + seq[epos:]
    else:
        conds.append((uu, port_before(seq, c)))
        if c < K: conds.append((vv, port_after(seq, c)))
        new = seq[:epos] + [(j, not r) for (j, r) in reversed(seq[epos:c])] + seq[c:]
    return new, conds, uu, vv

def class_facts(cls):
    k, e, cw, c1, c2 = cls
    P = [(j, False) for j in range(k)]
    u = port_before(P, e); v = port_after(P, e)
    a = port_after(P, 0); w = port_after(P, cw)
    P2 = [(j, True) for j in reversed(range(cw))] + [(j, False) for j in range(cw, k)]
    e2 = e if cw < e else cw - e
    X, cond1, _, _ = exit_(P, e, c1)
    Xp, cond2, _, _ = exit_(P2, e2, c2)
    facts = [(a, w)] + cond1 + cond2 + [((j, 'L'), (j + 1, 'F')) for j in range(k - 1) if j + 1 != e]
    return X, Xp, facts, (u, v)

def junc(seq):
    out = set()
    for (a, ra), (b, rb) in zip(seq, seq[1:]):
        out.add(frozenset(((a, 'F' if ra else 'L'), (b, 'L' if rb else 'F'))))
    return frozenset(out)

def canon(seq):
    seq = tuple(seq); r = tuple((j, not x) for j, x in reversed(seq))
    return min(seq, r)

def piece_test(cls, kmax=3):
    X, Xp, facts, uv = class_facts(cls)
    k = len(X)
    known = set(frozenset(f) for f in facts if f[0] != f[1]) | junc(X) | junc(Xp)
    V = {}
    for perm in itertools.permutations(range(k)):
        for sg in itertools.product((False, True), repeat=k):
            seq = tuple(zip(perm, sg)); J = junc(seq)
            if J <= known: V[canon(seq)] = J
    Xc, Xpc = canon(X), canon(Xp)
    assert Xc in V and Xpc in V
    if Xc == Xpc: return (0, 0, 0), [Xc]
    dist = {Xc: (0, 0, 0)}; par = {Xc: None}; pq = [((0, 0, 0), Xc)]
    while pq:
        c, z = heapq.heappop(pq)
        if dist[z] != c: continue
        for y in V:
            d = len(V[z] - V[y])
            if 1 <= d <= kmax:
                nc = (c[0] + (d == 3), c[1] + (d == 2), c[2] + 1)
                if y not in dist or nc < dist[y]:
                    dist[y] = nc; par[y] = z; heapq.heappush(pq, (nc, y))
    if Xpc not in dist: return None, None
    ch = [Xpc]
    while par[ch[-1]] is not None: ch.append(par[ch[-1]])
    return dist[Xpc], ch[::-1]

def fmt(seq):
    return '(' + ' '.join('K%d%s' % (j + 1, "'" if r else '') for j, r in seq) + ')'

if __name__ == '__main__':
    res = collections.Counter(); fails = []
    for ci, cls in enumerate(classes()):
        c, ch = piece_test(cls)
        res[None if c is None else (c[0], c[1])] += 1
        if c is None: fails.append((ci, cls))
        if '-v' in sys.argv:
            print(ci, cls, c, ' -> '.join(fmt(z) for z in ch) if ch else '')
    print('classes: piece-level chain profile (#L3 steps, #L2 steps) or None:', dict(res))
    print('classes without a piece-level chain:', fails)
