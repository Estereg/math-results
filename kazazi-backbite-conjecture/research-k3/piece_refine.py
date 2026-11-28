#!/usr/bin/env python3
"""For the classes without a piece-level chain: refine the pieces.  For a piece j we may
   (a) declare it a single vertex (its two ports are one vertex), or
   (b) declare |K_j| >= 2 and split it into (first vertex, rest) or (rest, last vertex).
Search, for each class, a set of such subcases (covering all piece lengths) each closed by a chain with steps <= 3."""
import itertools, heapq, sys
from piece_level import class_facts, canon
from gen_lemmas import classes

def solve(cls, single=(), detach=()):
    """single: set of pieces with one vertex; detach: list of (piece, 'F'|'L') split off as separate units."""
    X, Xp, facts, uv = class_facts(cls)
    k = len(X)
    # units: piece j -> list of unit ids in + direction; unit ports ('a',u)/('b',u)
    units = {}; nu = 0; vert = {}     # vert[(unit, end)] -> vertex name (to merge ports of single pieces)
    for j in range(k):
        if j in single:
            units[j] = [nu]; vert[(nu, 'a')] = vert[(nu, 'b')] = ('F', j); nu += 1
        elif (j, 'F') in detach:
            units[j] = [nu, nu + 1]
            vert[(nu, 'a')] = vert[(nu, 'b')] = ('F', j)
            vert[(nu + 1, 'a')] = ('i', j, 1); vert[(nu + 1, 'b')] = ('L', j); nu += 2
        elif (j, 'L') in detach:
            units[j] = [nu, nu + 1]
            vert[(nu, 'a')] = ('F', j); vert[(nu, 'b')] = ('i', j, 2)
            vert[(nu + 1, 'a')] = vert[(nu + 1, 'b')] = ('L', j); nu += 2
        else:
            units[j] = [nu]; vert[(nu, 'a')] = ('F', j); vert[(nu, 'b')] = ('L', j); nu += 1
    def pv(p):          # piece port -> vertex
        j, end = p
        if j in single: return ('F', j)
        return (end, j)
    def expand(seq):
        out = []
        for (j, r) in seq:
            us = units[j]
            out += [(x, r) for x in (us[::-1] if r else us)]
        return tuple(out)
    def junc(useq):
        s = set()
        for (a, ra), (b, rb) in zip(useq, useq[1:]):
            x = vert[(a, 'a' if ra else 'b')]; y = vert[(b, 'b' if rb else 'a')]
            s.add(frozenset((x, y)))
        return frozenset(s)
    def ucanon(useq):
        useq = tuple(useq); r = tuple((x, not s) for x, s in reversed(useq)); return min(useq, r)
    known = set()
    for (p, q) in facts:
        x, y = pv(p), pv(q)
        if x != y: known.add(frozenset((x, y)))
    Xu, Xpu = expand(X), expand(Xp)
    # internal junctions of split pieces are edges of every path
    known |= junc(Xu) | junc(Xpu)
    V = {}
    for perm in itertools.permutations(range(nu)):
        for sg in itertools.product((False, True), repeat=nu):
            useq = tuple(zip(perm, sg)); J = junc(useq)
            if all(len(e) == 2 for e in J) and J <= known: V[ucanon(useq)] = J
    a, b = ucanon(Xu), ucanon(Xpu)
    dist = {a: 0}; par = {a: None}; q = [a]
    for z in q:
        if z == b: break
        for y in V:
            if y not in dist and len(V[z] - V[y]) <= 3:
                dist[y] = dist[z] + 1; par[y] = z; q.append(y)
    if b not in dist: return None
    ch = [b]
    while par[ch[-1]] is not None: ch.append(par[ch[-1]])
    return ch[::-1]

if __name__ == '__main__':
    for ci in (60, 61, 82, 83):
        cls = classes()[ci]; k = cls[0]
        print('class', ci, cls)
        found = False
        for j in range(k):
            for end in ('F', 'L'):
                c1 = solve(cls, single={j})
                c2 = solve(cls, detach=[(j, end)])
                if c1 and c2:
                    print('   piece K%d: |K%d| = 1 -> chain of %d arrangements; |K%d| >= 2 with its %s vertex detached -> chain of %d' % (j + 1, j + 1, len(c1), j + 1, 'first' if end == 'F' else 'last', len(c2)))
                    found = True
        if not found: print('   no single-piece refinement works')
