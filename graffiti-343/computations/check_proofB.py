#!/usr/bin/env python3
"""Numerical case checks for the induction in the proof of Theorem B (REPORT.md, Section 4; paper, Appendix A).

For every tree T with 3 <= n <= NMAX it selects a case of the written proof, builds the reduced tree T',
and checks the numerical claims of that case:
   - some case applies,
   - T' is a tree with n' >= 3 (P5 and P6 are handled directly),
   - gamma_t(T) <= gamma_t(T') + k,
   - c2(T') <= c2(T) - (stated amount),
   - if T' is an exceptional path P_{4j+2} and the gain does not absorb the +1: the case label when T itself is
     exceptional, otherwise the case-specific condition on c2(T).
It does not construct the lifted total dominating sets, does not check the asserted shape of T, and in
Case 3A does not try every admissible sibling. This is supporting evidence, not a verification of the proof.
Logs produced before this wording was changed print "every proof step verified"; read that as
"numerical case checks passed".
gamma_t by the greedy of verify342.py on a BFS ordering (cross-checked by brute force for n <= 11).
usage: check_proofB.py NMAX
"""
import sys
from collections import Counter, deque
from verify342 import layouts, parents, gamma_t_brute

def gamma_t(adj):
    n = len(adj)
    order = [0]; par = {0: -1}
    for v in order:
        for w in adj[v]:
            if w not in par: par[w] = v; order.append(w)
    inD = set(); cd = set(); cnt = 0
    for v in reversed(order[1:]):
        p = par[v]
        if p not in inD and v not in cd:
            inD.add(p); cnt += 1
            if par[p] != -1: cd.add(par[p])
    if order[0] not in cd: cnt += 1
    return cnt

def c2(adj):
    D2 = {v for v in range(len(adj)) if len(adj[v]) == 2}
    seen = set(); c = 0
    for v in D2:
        if v in seen: continue
        c += 1; st = [v]; seen.add(v)
        while st:
            x = st.pop()
            for w in adj[x]:
                if w in D2 and w not in seen: seen.add(w); st.append(w)
    return c

def comp_of(adj, v):
    """component of <D2> containing v (v must have degree 2)"""
    D2 = {x for x in range(len(adj)) if len(adj[x]) == 2}
    assert v in D2
    seen = {v}; st = [v]
    while st:
        x = st.pop()
        for w in adj[x]:
            if w in D2 and w not in seen: seen.add(w); st.append(w)
    return seen

def delete(adj, R):
    R = set(R); keep = [v for v in range(len(adj)) if v not in R]; idx = {v: i for i, v in enumerate(keep)}
    new = [[idx[w] for w in adj[v] if w not in R] for v in keep]
    # must be a tree
    n = len(new)
    assert sum(len(a) for a in new) == 2 * (n - 1)
    if n:
        seen = {0}; st = [0]
        while st:
            x = st.pop()
            for w in new[x]:
                if w not in seen: seen.add(w); st.append(w)
        assert len(seen) == n
    return new

def bfs(adj, s):
    d = {s: 0}; q = deque([s]); par = {s: -1}
    while q:
        v = q.popleft()
        for w in adj[v]:
            if w not in d: d[w] = d[v] + 1; par[w] = v; q.append(w)
    return d, par

def is_exc_path(adj):
    return max(len(a) for a in adj) <= 2 and len(adj) % 4 == 2 and len(adj) >= 3

def eps(adj): return 1 if is_exc_path(adj) else 0

def holds(adj):
    """the statement of Theorem B for this tree (used as 'induction hypothesis' on T' and as goal on T)"""
    return 2 * gamma_t(adj) <= len(adj) + c2(adj) + eps(adj)

def longest_paths(adj):
    n = len(adj); out = []; best = 0
    for s in range(n):
        if len(adj[s]) != 1: continue
        d, par = bfs(adj, s)
        m = max(d.values())
        if m < best: continue
        if m > best: best = m; out = []
        for t in range(n):
            if d[t] == m:
                p = [t]
                while par[p[-1]] != -1: p.append(par[p[-1]])
                out.append(p[::-1])            # v0 = s (a leaf), ..., vd = t
    return best, out

def check_tree(adj, stats):
    n = len(adj); deg = [len(a) for a in adj]
    g = gamma_t(adj); C2 = c2(adj); e = eps(adj)
    d, paths = longest_paths(adj)
    leaves = lambda v: [w for w in adj[v] if deg[w] == 1]

    def finish(case, Tp, k, drop, exc_c2=None):
        """generic bookkeeping: gamma_t(T) <= gamma_t(T')+k ; c2(T') <= c2(T) - drop (drop may be negative)"""
        n2 = len(Tp)
        assert n2 >= 3, (case, 'order of T-prime')
        g2 = gamma_t(Tp)
        assert g <= g2 + k, (case, 'gamma step')
        assert c2(Tp) <= C2 - drop, (case, 'c2 step')
        assert holds(Tp)
        if eps(Tp) == 0:
            # arithmetic of the proof: gain = (n - n') + drop >= 2k
            assert (n - n2) + drop >= 2 * k, (case, 'gain')
        else:
            if (n - n2) + drop >= 2 * k + 1:
                pass                                       # gain large enough even for an exceptional T'
            elif e == 1:
                assert case == '3A-i'                      # T itself is the path P_{4j+6}
            else:
                assert exc_c2 is not None and exc_c2(C2), (case, 'exceptional T-prime: stated c2(T)', C2)
                assert 2 * (g2 + k) <= n + C2
        stats[case + (' [T-prime exceptional]' if eps(Tp) else '')] += 1
        return True

    # ---- base cases
    if d == 2:
        assert g == 2 and (4 <= n + C2); stats['diam 2'] += 1; return
    if d == 3:
        assert g == 2 and n >= 4; stats['diam 3'] += 1; return
    assert n >= 5
    # ---- case (1): a vertex with two leaf neighbours
    for s in range(n):
        if len(leaves(s)) >= 2:
            assert deg[s] >= 3
            Tp = delete(adj, [leaves(s)[0]])
            finish('1', Tp, 0, -1 if deg[s] == 3 else 0, exc_c2=lambda c: c == 1)
            if deg[s] > 3: assert c2(Tp) == C2
            return
    # from here on every support vertex has exactly one leaf neighbour
    def children(v, p): return [w for w in adj[v] if w != p]
    def is_P2_top(y, p):   # y child of p: deg 2, its child a leaf
        return deg[y] == 2 and all(deg[w] == 1 for w in children(y, p))
    def is_P3_top(y, p):
        if deg[y] != 2: return False
        z = children(y, p)[0]
        return is_P2_top(z, y)
    # ---- cases (2), (3B): try every longest path
    for P in paths:
        v0, v1, v2, v3 = P[0], P[1], P[2], P[3]
        assert deg[v1] == 2                                              # F1
        ch = children(v2, v3)
        assert all(deg[c] == 1 or is_P2_top(c, v2) for c in ch)          # F2
        tops = [c for c in ch if is_P2_top(c, v2)]
        if len(tops) >= 2:                                               # case (2)
            u1 = [c for c in tops if c != v1][0]; u0 = children(u1, v2)[0]
            assert comp_of(adj, u1) == {u1}
            finish('2', delete(adj, [u0, u1]), 1, 1)
            return
    for P in paths:
        v0, v1, v2, v3 = P[0], P[1], P[2], P[3]
        ch = children(v2, v3)
        if any(deg[c] == 1 for c in ch):                                 # case (3B)
            assert deg[v2] == 3 and comp_of(adj, v1) == {v1}
            finish('3B', delete(adj, [v0, v1]), 1, 0, exc_c2=lambda c: c == 2)
            return
    # ---- case (3A): for every longest path deg(v1) = deg(v2) = 2
    for P in paths: assert deg[P[1]] == 2 and deg[P[2]] == 2
    def case3A(P):
        v0, v1, v2, v3, v4 = P[:5]
        if deg[v3] == 2:                                                     # (3A-i)
            if n - 4 == 1:
                assert n == 5 and g <= 3 and 2 * g <= n + C2; stats['3A-i P5'] += 1; return
            if n - 4 == 2:
                assert n == 6 and e == 1 and g <= 4; stats['3A-i P6'] += 1; return
            finish('3A-i', delete(adj, [v0, v1, v2, v3]), 2, 0, exc_c2=lambda c: c >= 2)
            return
        ch = children(v3, v4)
        # classification of the children of v3
        for c in ch: assert deg[c] == 1 or is_P2_top(c, v3) or is_P3_top(c, v3), 'children of v3'
        lf = [c for c in ch if deg[c] == 1]
        p2 = [c for c in ch if is_P2_top(c, v3)]
        p3 = [c for c in ch if is_P3_top(c, v3)]
        assert len(lf) <= 1 and v2 in p3
        assert comp_of(adj, v1) == {v1, v2}
        if lf:                                                               # (alpha)
            finish('3A-ii-alpha', delete(adj, [v0, lf[0]]), 1, 0, exc_c2=lambda c: c == 2)
        elif len(p3) >= 2:                                                   # (beta)
            u2 = [c for c in p3 if c != v2][0]; u1 = children(u2, v3)[0]; u0 = children(u1, u2)[0]
            finish('3A-ii-beta', delete(adj, [u0, u1, u2]), 2, 1, exc_c2=lambda c: c == 3)
        else:                                                                # (gamma)
            assert p2
            finish('3A-ii-gamma', delete(adj, [v0, v1, v2]), 2, 1, exc_c2=lambda c: c == 3)
    for P in paths:                      # the proof fixes ONE longest path; we check EVERY choice
        case3A(P)

    return

if __name__ == '__main__':
    NMAX = int(sys.argv[1])
    for n in range(3, NMAX + 1):
        stats = Counter(); tot = 0
        for lay in layouts(n):
            par = parents(lay)
            adj = [[] for _ in range(n)]
            for v in range(1, n): adj[v].append(par[v]); adj[par[v]].append(v)
            if n <= 11: assert gamma_t(adj) == gamma_t_brute(adj)
            assert holds(adj)
            check_tree(adj, stats); tot += 1
        print(f'n={n}: {tot} trees, numerical case checks passed;', dict(sorted(stats.items())), flush=True)
