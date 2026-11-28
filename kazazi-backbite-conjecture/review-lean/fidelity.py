#!/usr/bin/env python3
"""Compare the paper's backbite / R(G) (arXiv:2610.05068, §1, §2 Obs. 2.1) with a literal
transcription of Kazazi/Defs.lean (BBStep front/back/reverse, Reach), on small graphs.

Three independent move definitions are compared on every Hamiltonian path:
  paper1 : §1 text: endpoint w1, index k>=3, {w1,wk} in E, result w_{k-1}..w1 w_k..w_n;
           "a backbite at w_n is symmetric" = the same move on the reversed sequence.
  paper2 : abstract: add an edge {u,v} of G at an endpoint u, delete an edge of the path at v,
           keep the result if it is a Hamiltonian path (edge-set computation, no indices).
  lean   : BBStep.front / BBStep.back on lists (0-based P[k-1]), BBStep.reverse.
Vertices of R(G) = Hamiltonian paths up to reversal (canonical form min(P, P^R)).
usage: python3 -I fidelity.py [seed] [n7_trials]
(for n = 7 the Reach-vs-component check runs from ~12 sample paths per graph)
"""
import itertools, random, sys
from collections import deque

def ham_paths(n, adj):
    return [p for p in itertools.permutations(range(n))
            if all(adj[p[i]][p[i + 1]] for i in range(n - 1))]

def canon(p):
    return min(tuple(p), tuple(reversed(p)))

# ---------- paper, §1 text ----------
def paper1_moves(p, adj):
    n = len(p); out = set()
    for seq in (p, tuple(reversed(p))):          # backbite at w1 of seq; at wn = symmetric
        w = (None,) + tuple(seq)                 # 1-based
        for k in range(3, n + 1):
            if adj[w[1]][w[k]]:
                out.add(canon(tuple(w[k - 1:0:-1]) + tuple(w[k:])))
    return out

# ---------- paper, abstract (edge flip) ----------
def edges_of(p):
    return frozenset(frozenset((p[i], p[i + 1])) for i in range(len(p) - 1))

def path_from_edges(n, E):
    if n == 1:
        return (0,) if not E else None
    if len(E) != n - 1: return None
    nb = {v: [] for v in range(n)}
    for e in E:
        a, b = tuple(e); nb[a].append(b); nb[b].append(a)
    if any(len(nb[v]) > 2 for v in nb): return None
    ends = [v for v in nb if len(nb[v]) == 1]
    if len(ends) != 2: return None
    seq = [ends[0]]; prev = None
    while len(seq) < n:
        nxt = [x for x in nb[seq[-1]] if x != prev]
        if not nxt: return None
        prev = seq[-1]; seq.append(nxt[0])
    return canon(seq) if len(set(seq)) == n else None

def paper2_moves(p, adj):
    n = len(p); out = set(); E = edges_of(p)
    if n < 2: return out
    for u in {p[0], p[-1]}:
        for v in range(n):
            if v == u or not adj[u][v] or frozenset((u, v)) in E: continue
            for e in E:
                if v in e:
                    q = path_from_edges(n, (E - {e}) | {frozenset((u, v))})
                    if q is not None: out.add(q)
    return out

# ---------- Lean transcription ----------
def lean_steps(P, adj):
    """all Q with BBStep G P Q (P any list)."""
    n = len(P); out = []
    for k in range(3, n + 1):                     # front: 3<=k<=len, Adj P[0] P[k-1]
        if adj[P[0]][P[k - 1]]:
            out.append(tuple(reversed(P[:k - 1])) + tuple(P[k - 1:]))
    for i in range(1, n - 1):                     # back: 1<=i, i+2<=len, Adj P[len-1] P[i-1]
        if adj[P[n - 1]][P[i - 1]]:
            out.append(tuple(P[:i]) + tuple(reversed(P[i:])))
    out.append(tuple(reversed(P)))               # reverse
    return out

def lean_reach(P, adj, with_reverse=True):
    seen = {tuple(P)}; dq = deque([tuple(P)])
    while dq:
        x = dq.popleft()
        for y in lean_steps(x, adj):
            if not with_reverse and y == tuple(reversed(x)) and not _is_move(x, y, adj):
                continue
            if y not in seen: seen.add(y); dq.append(y)
    return seen

def _is_move(x, y, adj):
    return any(y == z for z in lean_steps(x, adj)[:-1])

def components(nodes, nbrs):
    comp = {}; c = 0
    for s in nodes:
        if s in comp: continue
        comp[s] = c; dq = deque([s])
        while dq:
            x = dq.popleft()
            for y in nbrs[x]:
                if y not in comp: comp[y] = c; dq.append(y)
        c += 1
    return comp, c

def check_graph(n, adj, stats):
    H = ham_paths(n, adj)
    Hset = set(H)
    V = sorted({canon(p) for p in H})
    nb1 = {c: paper1_moves(c, adj) for c in V}
    nb2 = {c: paper2_moves(c, adj) for c in V}
    for c in V:
        assert nb1[c] == nb2[c], ("paper defs differ", n, c)
        assert c not in nb1[c] or True
    for p in H:
        lean_nb = {canon(q) for q in lean_steps(p, adj)[:-1]}
        assert lean_nb == nb1[canon(p)], ("lean step set differs", n, p, lean_nb, nb1[canon(p)])
        for q in lean_steps(p, adj):
            assert q in Hset, ("step leaves Ham paths", p, q)
    # R(G) adjacency is symmetric (invertibility) -- sanity of the paper model
    for c in V:
        for d in nb1[c]:
            assert c in nb1[d] or c == d
    comp, ncomp = components(V, nb1)
    dirac = all(n <= 2 * sum(adj[v]) for v in range(n))
    mindeg_ok = n == 0 or min(sum(adj[v]) for v in range(n)) >= n / 2
    assert dirac == mindeg_ok
    # Lean Reach vs R(G) components (all pairs, from each Ham path)
    for p in (H if n <= 6 else H[::max(1, len(H) // 12)]):
        R = lean_reach(p, adj)
        expect = {q for q in H if comp[canon(q)] == comp[canon(p)]}
        assert R == expect, ("Reach != component", n, p)
    stats['graphs'] += 1; stats['paths'] += len(H)
    if dirac and H:
        stats['dirac'] += 1
        if ncomp > 1: stats['dirac_disconnected'].append((n, adj))
        # oriented variant: front/back only, no reverse constructor
        for p in H[:4]:
            R = lean_reach(p, adj, with_reverse=False)
            if tuple(reversed(p)) not in R: stats['oriented_fail'] += 1
            stats['oriented_tested'] += 1
    if ncomp > 1: stats['disconnected'] += 1

def graph_from_mask(n, mask):
    adj = [[False] * n for _ in range(n)]
    for b, (i, j) in enumerate(itertools.combinations(range(n), 2)):
        if mask >> b & 1: adj[i][j] = adj[j][i] = True
    return adj

def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    rnd = random.Random(seed)
    stats = dict(graphs=0, paths=0, dirac=0, disconnected=0, dirac_disconnected=[],
                 oriented_fail=0, oriented_tested=0)
    for n in range(0, 6):
        m = n * (n - 1) // 2
        for mask in range(1 << m):
            check_graph(n, graph_from_mask(n, mask), stats)
        print(f"n={n}: all {1 << m} labelled graphs ok", flush=True)
    for n, trials in ((6, 1500), (7, int(sys.argv[2]) if len(sys.argv) > 2 else 60)):
        m = n * (n - 1) // 2
        for _ in range(trials):
            p = rnd.choice([0.5, 0.7, 0.85])
            mask = sum(1 << b for b in range(m) if rnd.random() < p)
            check_graph(n, graph_from_mask(n, mask), stats)
        print(f"n={n}: {trials} random graphs ok", flush=True)
    # H_2 of §7 (t = 2): a,b,h1,h2 = K4 minus ab; x~a, y~b. Every R-vertex isolated.
    a, b, h1, h2, x, y = range(6)
    adj = [[False] * 6 for _ in range(6)]
    for u, v in [(a, h1), (a, h2), (b, h1), (b, h2), (h1, h2), (x, a), (y, b)]:
        adj[u][v] = adj[v][u] = True
    H = ham_paths(6, adj)
    R = lean_reach(H[0], adj)
    print(f"H_2: {len({canon(p) for p in H})} R-vertices, Lean Reach from one path reaches "
          f"{len(R)} lists ({sorted(R)})")
    stats['dirac_disconnected'] = len(stats['dirac_disconnected'])
    print(stats)

if __name__ == '__main__':
    main()
