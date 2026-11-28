#!/usr/bin/env python3
"""Does the DLPW 2010 bound gamma_t <= (n+|S*|)/2 (catalogue 332) imply 342 and 344 for n <= NMAX?
342: gamma_t <= A(Tbar) + ceil(|S*|/2);  344: gamma_t <= A(Tbar) - 1 + c(<N(L) u L>).
Checks the implication floor((n+|S*|)/2) <= RHS, which uses only the 332 bound."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref_check import all_trees, ann

def comps(adj, X):
    X = set(X); seen = set(); c = 0
    for v in X:
        if v in seen: continue
        c += 1; st = [v]; seen.add(v)
        while st:
            x = st.pop()
            for w in adj[x]:
                if w in X and w not in seen: seen.add(w); st.append(w)
    return c

nmax = int(sys.argv[1]); T = all_trees(nmax); bad = {342: [], 344: []}
for n in range(3, nmax + 1):
    for adj in T[n]:
        deg = [len(a) for a in adj]
        L = {v for v in range(n) if deg[v] == 1}
        S = {w for v in L for w in adj[v]}
        Sstar = [s for s in S if not any(w in S for w in adj[s])]
        Ab = ann([n - 1 - d for d in deg])
        b332 = (n + len(Sstar)) // 2
        if b332 > Ab + (len(Sstar) + 1) // 2: bad[342].append(adj)
        if b332 > Ab - 1 + comps(adj, L | S): bad[344].append((n, adj))
print({k: len(v) for k, v in bad.items()}); print(bad[344][:3])
