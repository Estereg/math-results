"""WOWII 344, both readings, on all trees with 3 <= n <= NMAX (default 14). Pure Python.

Trees: all rooted trees as nested sorted tuples, deduplicated by a centre-rooted canonical form
(counts compared with A000055). gamma_t by brute force over vertex subsets in increasing size
(no DP). For each tree:
  A(G)  = largest k with (sum of the k smallest degrees of G) <= |E(G)|     (WOWII def. 89)
  c     = number of components of <N(L) u L>, L = leaves
  variant (folder graffiti-344-AT-reading):  gamma_t <= A(T)    - 1 + c
  catalogue (live JSON, overline on T):     gamma_t <= A(Tbar) - 1 + c
  DHH:                                       gamma_t <= A(T) + 1
  lemma: if c == 1 then V = S u L and gamma_t <= A(T)
  and the comparison A(Tbar) <= A(T) (if it holds, the catalogue form implies the variant).
"""
import sys
from itertools import combinations

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 14
A000055 = [1, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320]

rooted = {1: [()]}


def gen_rooted(n):
    # multisets of rooted trees with total size n-1, as non-increasing tuples (by (size, form))
    out = []

    def rec(rem, maxkey, acc):
        if rem == 0:
            out.append(tuple(acc))
            return
        for s in range(min(rem, maxkey[0]), 0, -1):
            for t in rooted[s]:
                key = (s, t)
                if key <= maxkey:
                    acc.append(t)
                    rec(rem - s, key, acc)
                    acc.pop()

    rec(n - 1, (n, ((),) * n), [])
    return out


def size(t):
    return 1 + sum(size(c) for c in t)


for n in range(2, NMAX + 1):
    rooted[n] = gen_rooted(n)


def to_adj(t):
    adj = [[]]

    def build(t, v):
        for c in t:
            w = len(adj)
            adj.append([])
            adj[v].append(w)
            adj[w].append(v)
            build(c, w)

    build(t, 0)
    return adj


def canon(adj, root, parent=-1):
    return "(" + "".join(sorted(canon(adj, w, root) for w in adj[root] if w != parent)) + ")"


def free_canon(adj):
    n = len(adj)
    deg = [len(a) for a in adj]
    leaves = [v for v in range(n) if deg[v] <= 1]
    rem = n
    removed = [False] * n
    while rem > 2:
        nxt = []
        for v in leaves:
            removed[v] = True
            rem -= 1
            for w in adj[v]:
                if not removed[w]:
                    deg[w] -= 1
                    if deg[w] == 1:
                        nxt.append(w)
        leaves = nxt
    centres = [v for v in range(n) if not removed[v]]
    return min(canon(adj, c) for c in centres) if len(centres) == 1 else \
        "E" + "".join(sorted(canon(adj, c, d) for c, d in (centres, centres[::-1])))


def annihilation(degs, m):
    s = 0
    k = 0
    for d in sorted(degs):
        if s + d <= m:
            s += d
            k += 1
        else:
            break
    return k


def gamma_t(adj):
    n = len(adj)
    nb = [sum(1 << w for w in adj[v]) for v in range(n)]
    full = (1 << n) - 1
    for k in range(1, n + 1):
        for D in combinations(range(n), k):
            cov = 0
            for v in D:
                cov |= nb[v]
            if cov == full:
                return k
    raise AssertionError


def components(adj, X):
    X = set(X)
    seen = set()
    c = 0
    for s in X:
        if s in seen:
            continue
        c += 1
        st = [s]
        seen.add(s)
        while st:
            v = st.pop()
            for w in adj[v]:
                if w in X and w not in seen:
                    seen.add(w)
                    st.append(w)
    return c


stats = dict(trees=0, variant_fail=0, catalogue_fail=0, dhh_fail=0, lemma_fail=0, cmp_fail=0,
             variant_eq=0, catalogue_eq=0, c1=0)
for n in range(3, NMAX + 1):
    forms = {}
    for t in rooted[n]:
        adj = to_adj(t)
        forms.setdefault(free_canon(adj), adj)
    assert len(forms) == A000055[n], (n, len(forms))
    for adj in forms.values():
        stats["trees"] += 1
        degs = [len(a) for a in adj]
        m = n - 1
        A = annihilation(degs, m)
        Abar = annihilation([n - 1 - d for d in degs], n * (n - 1) // 2 - m)
        L = [v for v in range(n) if degs[v] == 1]
        NL = {w for v in L for w in adj[v]}
        S = NL  # n > 2: no two leaves adjacent, so N(L) is the set of support vertices
        c = components(adj, NL | set(L))
        g = gamma_t(adj)
        stats["variant_fail"] += g > A - 1 + c
        stats["catalogue_fail"] += g > Abar - 1 + c
        stats["variant_eq"] += g == A - 1 + c
        stats["catalogue_eq"] += g == Abar - 1 + c
        stats["dhh_fail"] += g > A + 1
        stats["cmp_fail"] += Abar > A
        if c == 1:
            stats["c1"] += 1
            stats["lemma_fail"] += not (len(S) + len(L) == n and g <= A)
    print(n, len(forms), dict(stats), flush=True)
