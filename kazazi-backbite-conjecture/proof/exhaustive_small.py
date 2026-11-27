#!/usr/bin/env python3
"""Exhaustive end-to-end test of the Key Lemma on small graphs.
stdin: graph6 lines (graphs with min degree >= n/2, e.g. from  geng -d4 7).
For every non-edge uv of F, every Hamiltonian path P of F+uv through uv (both orientations are covered because
we take every path with u before v AND apply moves at the first vertex; the mirror statement is the same statement
for the pair (v,u)), every backbite at the first vertex that keeps uv (including the trivial one), every exit E1 of P
and every exit E2 of P':
   - the lemma class / shape variant exists and the instance is a model of its world,
   - the stored certificate is replayed on the instance (explicit backbite sequence in F from E1 to E2).
Also checks that every P has an exit.   usage: exhaustive_small.py [max_paths_per_(graph,uv)] < graphs.g6"""
import sys, random
from gen_lemmas import classes, build as gbuild
from cert import match_models, replay, is_path
from coverage_test import exits_given, exits_canonical, canon, cert_for

def read_g6(line):
    line = line.strip(); n = ord(line[0]) - 63
    bits = []
    for ch in line[1:]:
        x = ord(ch) - 63
        bits += [(x >> s) & 1 for s in (5, 4, 3, 2, 1, 0)]
    adj = [set() for _ in range(n)]; t = 0
    for j in range(1, n):
        for i in range(j):
            if bits[t]: adj[i].add(j); adj[j].add(i)
            t += 1
    return n, adj

def ham_paths_through(adj, n, u, v):
    """all Hamiltonian paths of F+uv containing uv, oriented with u immediately before v"""
    out = []
    def ext_left(path, used):       # extend at the front
        yield path
    # build: left part ending at u (reversed growth), right part starting at v
    def grow_right(path, used):
        if len(path) == n: out.append(list(path)); return
        last = path[-1]
        for y in adj[last]:
            if not used >> y & 1:
                path.append(y); grow_right(path, used | 1 << y); path.pop()
    def grow_left(left, used):
        # left: list from u backwards (left[-1] is the current first vertex)
        grow_right(left[::-1] + [v], used)       # stop growing left here... but right growth must use all remaining
        first = left[-1]
        for y in adj[first]:
            if not used >> y & 1:
                left.append(y); grow_left(left, used | 1 << y); left.pop()
    grow_left([u], 1 << u | 1 << v)
    return out

def main():
    cap = int(sys.argv[1]) if len(sys.argv) > 1 else 10**9
    rng = random.Random(7)
    cl = classes(); clidx = {c: i for i, c in enumerate(cl)}
    usedports = {}
    tot = {'graphs': 0, 'uv': 0, 'paths': 0, 'pairs': 0, 'go': 0, 'goal': 0}
    for line in sys.stdin:
        n, adj = read_g6(line)
        if any(2 * len(a) < n for a in adj): continue
        tot['graphs'] += 1
        for u in range(n):
            for v in range(n):
                if u == v or v in adj[u]: continue
                tot['uv'] += 1
                paths = ham_paths_through(adj, n, u, v)
                if len(paths) > cap: paths = rng.sample(paths, cap)
                for P in paths:
                    tot['paths'] += 1
                    m = P.index(u) + 1
                    ex = exits_given(adj, P, m)
                    assert ex, 'no exit'
                    a = P[0]
                    for j in range(1, n):
                        if j == m or P[j] not in adj[a]: continue
                        P2 = P[:j][::-1] + P[j:]
                        e2 = m if j < m else j - m
                        ex2 = exits_given(adj, P2, e2)
                        assert ex2
                        for c1, E1 in ex.items():
                            for c2, E2 in ex2.items():
                                marks = {m, j}
                                if 0 < c1 < n: marks.add(c1)
                                if 0 < c2 < j: marks.add(j - c2)
                                elif j < c2 < n: marks.add(c2)
                                bs = sorted(marks); k = len(bs) + 1
                                pos = {b: i + 1 for i, b in enumerate(bs)}; pos[0] = 0; pos[n] = k
                                cw = pos[j]
                                c2i = 0 if c2 == 0 else (cw - pos[j - c2] if c2 < j else (cw if c2 == j else pos[c2]))
                                cls = (k, pos[m], cw, pos[c1], c2i)
                                if cls not in usedports: usedports[cls] = gbuild(*cls, None, dry=True)
                                used = usedports[cls]
                                bounds = [0] + bs + [n]; st = []
                                for t in range(k):
                                    ln = bounds[t + 1] - bounds[t]
                                    f = (t, 'F') in used; l = (t, 'L') in used
                                    if f and l: st.append('X' if ln == 1 else 'FL' if ln == 2 else 'FSL')
                                    elif f: st.append('F' if ln == 1 else 'FS')
                                    elif l: st.append('L' if ln == 1 else 'SL')
                                    else: st.append('S')
                                st = tuple(st)
                                store = cert_for(clidx[cls])
                                tr = store.get(st)
                                if tr is None:
                                    w = gbuild(*cls, st)
                                    tr = next(t_ for t_ in store.values() if t_[1] == w)
                                ms = match_models(tr[1], adj, E1, E2)
                                assert ms, ('world not satisfied', cls, st)
                                s = {'go': 0, 'goal': 0}
                                replay(tr, ms[0], E1, E2, s)
                                tot['pairs'] += 1; tot['go'] += s['go']; tot['goal'] += s['goal']
    print(tot)

if __name__ == '__main__':
    main()
