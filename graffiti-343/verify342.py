#!/usr/bin/env python3
"""WOWII 342 verification, written independently of ../referee/trees_ref.py and ../repo/scripts.

For every tree T with 3 <= n <= NMAX (free trees from networkx's Wright-Richmond-Odlyzko-McKay level-sequence
generator, counts checked against OEIS A000055) it checks
  (a) gamma_t <= A + 1                                  (Desormeaux-Haynes-Henning inequality)
  (b) gamma_t <= A + ceil(isolates(<S>)/2)              (WOWII 342, literal)
  (c) two adjacent support vertices  =>  gamma_t <= A   (Theorem 1 of REPORT.md)
  (d) gamma_t = A + 1  <=>  T in Gamma                  (DHH characterization as quoted by Hua-Hua-Klavzar-Xu)
  (e) every T in Gamma has an independent support set   (Lemma 1 of REPORT.md)
gamma_t: bottom-up greedy (not the DP used elsewhere); cross-checked by subset brute force for n <= BRUTE.
usage: verify342.py NMIN NMAX [BRUTE]
"""
import sys
from itertools import combinations
import networkx, importlib
nit = sys.modules['networkx.generators.nonisomorphic_trees']

A000055 = [1, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867, 317955,
           823065, 2144505, 5623756, 14828074, 39299897]

def layouts(n):
    lay = list(range(n // 2 + 1)) + list(range(1, (n + 1) // 2))
    while lay is not None:
        lay = nit._next_tree(lay)
        if lay is not None:
            yield lay
            lay = nit._next_rooted_tree(lay)

def parents(lay):
    """level sequence in preorder -> parent array (root 0 has parent -1)"""
    last = {}
    par = [-1] * len(lay)
    for i, lv in enumerate(lay):
        if i: par[i] = last[lv - 1]
        last[lv] = i
    return par

def gamma_t_greedy(par):
    n = len(par)
    inD = [False] * n; cd = [False] * n   # cd[v]: some child of v is in D
    cnt = 0
    for v in range(n - 1, 0, -1):
        p = par[v]
        if not (inD[p] or cd[v]):
            inD[p] = True; cnt += 1
            if p: cd[par[p]] = True
    if not cd[0]: cnt += 1
    return cnt

def gamma_t_brute(adj):
    n = len(adj); nb = [sum(1 << w for w in a) for a in adj]
    for k in range(2, n + 1):
        for X in combinations(range(n), k):
            m = sum(1 << v for v in X)
            if all(nb[v] & m for v in range(n)): return k

def canon(adj):
    n = len(adj); deg = [len(a) for a in adj]; alive = [True] * n; rem = n
    layer = [v for v in range(n) if deg[v] <= 1]
    while rem > 2:
        nxt = []
        for v in layer:
            alive[v] = False; rem -= 1
            for w in adj[v]:
                if alive[w]:
                    deg[w] -= 1
                    if deg[w] == 1: nxt.append(w)
        layer = nxt
    def enc(v, p): return '(' + ''.join(sorted(enc(w, v) for w in adj[v] if w != p)) + ')'
    return min(enc(c, -1) for c in range(n) if alive[c])

def gamma_family_full(nmax):
    """Chen-Sohn family Gamma (labelled trees with statuses A/B/C, kept up to status-preserving isomorphism);
    returns {n: set of unlabelled canonical forms}. Also asserts Lemma 1 on every member."""
    def lcanon(adj, sta):
        n = len(adj)
        def enc(v, p): return '(' + sta[v] + ''.join(sorted(enc(w, v) for w in adj[v] if w != p)) + ')'
        return min(enc(c, -1) for c in range(n))
    T0 = ([[1], [0, 2], [1, 3], [2, 4], [3, 5], [4]], list("CABBAC"))
    by_n = {6: {lcanon(*T0): T0}}
    out = {}
    for n in range(6, nmax + 1):
        cur = by_n.pop(n, {})
        out[n] = set()
        for adj, sta in cur.values():
            out[n].add(canon(adj))
            deg = [len(a) for a in adj]
            S = {adj[v][0] for v in range(n) if deg[v] == 1}
            assert all(sta[v] == 'C' for v in range(n) if deg[v] == 1)
            assert all(sta[v] == 'A' for v in S)
            assert not any(sta[v] == 'A' and sta[w] == 'A' for v in range(n) for w in adj[v])
            assert not any(w in S for v in S for w in adj[v])            # Lemma 1
            for y in range(n):
                if sta[y] == 'C' and deg[y] == 1 and n + 4 <= nmax:
                    a2 = [x[:] for x in adj] + [[y, n + 1], [n, n + 2], [n + 1, n + 3], [n + 2]]
                    a2[y].append(n); s2 = sta + ['B', 'B', 'A', 'C']
                    by_n.setdefault(n + 4, {})[lcanon(a2, s2)] = (a2, s2)
                if sta[y] == 'B' and n + 3 <= nmax:
                    a2 = [x[:] for x in adj] + [[y, n + 1], [n, n + 2], [n + 1]]
                    a2[y].append(n); s2 = sta + ['B', 'A', 'C']
                    by_n.setdefault(n + 3, {})[lcanon(a2, s2)] = (a2, s2)
    return out

if __name__ == '__main__':
    NMIN, NMAX = int(sys.argv[1]), int(sys.argv[2])
    BRUTE = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    Gam = gamma_family_full(NMAX)
    for n in range(max(3, NMIN), NMAX + 1):
        tot = 0; nadj = 0; minslack = 10 ** 9; eq342 = 0; ext = set(); noiso = 0
        for lay in layouts(n):
            tot += 1
            par = parents(lay)
            g = gamma_t_greedy(par)
            deg = [1] * n; deg[0] = 0
            for v in range(1, n): deg[par[v]] += 1
            ds = sorted(deg); s = 0; A = 0
            for x in ds:
                if s + x > n - 1: break
                s += x; A += 1
            sup = [False] * n
            for v in range(1, n):
                if deg[v] == 1: sup[par[v]] = True
                elif deg[par[v]] == 1: sup[v] = True          # root is a leaf
            hasnb = [False] * n
            for v in range(1, n):
                if sup[v] and sup[par[v]]: hasnb[v] = hasnb[par[v]] = True
            iso = sum(1 for v in range(n) if sup[v] and not hasnb[v])
            adjS = any(hasnb)
            if n <= BRUTE:
                adj = [[] for _ in range(n)]
                for v in range(1, n): adj[v].append(par[v]); adj[par[v]].append(v)
                assert g == gamma_t_brute(adj), lay
                # literal definitions of S and isolates
                S = {v for v in range(n) if any(len(adj[w]) == 1 for w in adj[v])}
                assert S == {v for v in range(n) if sup[v]}
                assert iso == sum(1 for v in S if not any(w in S for w in adj[v]))
            assert g <= A + 1, ('DHH fails', lay)
            assert g <= A + (iso + 1) // 2, ('342 FAILS', lay)
            if g == A + (iso + 1) // 2: eq342 += 1
            if iso == 0: noiso += 1
            if adjS:
                nadj += 1
                assert g <= A, ('Theorem 1 fails', lay)
                minslack = min(minslack, A - g)
            if g == A + 1:
                adj = [[] for _ in range(n)]
                for v in range(1, n): adj[v].append(par[v]); adj[par[v]].append(v)
                c = canon(adj); assert c not in ext; ext.add(c)
        assert tot == A000055[n], (n, tot)
        assert ext == Gam.get(n, set()), ('characterization mismatch', n, len(ext), len(Gam.get(n, ())))
        print(f'n={n}: {tot} trees; 342 OK (equality {eq342}); no isolated support: {noiso}; adjacent supports: {nadj}, '
              f'min A-gamma_t there = {minslack}; gamma_t=A+1: {len(ext)} = |Gamma_n| = {len(Gam.get(n, ()))}', flush=True)
