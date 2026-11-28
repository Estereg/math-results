#!/usr/bin/env python3
"""Independent referee checks for graffiti343.tex (written without reading the other scripts' code paths).

usage: python3 -I ref_check.py NMAX

1. Theorem thm:support, construction checked literally: for every tree, every choice of
   s0 in S, every neighbour r of s0 in T-R, and every choice function f (all leaf choices),
   D_A and D_B are total dominating sets and |D_A| + |D_B| = n + s2.
2. Lemma lem:path: the explicit sets are TDSs of the stated sizes (n <= 200), and the exact
   value formula agrees with brute force / DP.
3. Appendix A: for every tree, every applicable case instance (every longest path, every
   vertex s in Case 1, every sibling c in 3A-ii), every MINIMUM TDS D' of T' is lifted exactly
   as the text says (including the swap steps of Case 2 and 3A-ii-alpha); the lift must be a TDS
   of T of size |D'| + k. The stated changes of c2, and the stated c2(T) when T' is exceptional,
   are checked, and so is the final inequality.
4. Prop. prop:Atbar, Cor. cor:AtbAT, Prop. prop:sharp (a)-(d), the spider example.
"""
import sys
from itertools import product, combinations


def centres(adj):
    n = len(adj)
    if n <= 2:
        return list(range(n))
    deg = [len(a) for a in adj]
    rem = set(range(n))
    layer = [v for v in range(n) if deg[v] == 1]
    while len(rem) > 2:
        nxt = []
        for v in layer:
            rem.discard(v)
            for w in adj[v]:
                if w in rem:
                    deg[w] -= 1
                    if deg[w] == 1:
                        nxt.append(w)
        layer = nxt
    return sorted(rem)


def enc(adj, v, p):
    return "0" + "".join(sorted(enc(adj, w, v) for w in adj[v] if w != p)) + "1"


def canon(adj):
    return min(enc(adj, c, -1) for c in centres(adj))


def all_trees(nmax):
    out = {1: [[[]]]}
    for n in range(2, nmax + 1):
        seen = {}
        for adj in out[n - 1]:
            for v in range(n - 1):
                new = [list(a) for a in adj] + [[v]]
                new[v].append(n - 1)
                c = canon(new)
                seen.setdefault(c, new)
        out[n] = list(seen.values())
    return out


def nbmask(adj):
    return [sum(1 << w for w in a) for a in adj]


def is_tds(adj, D):
    Dm = sum(1 << v for v in D)
    return all(m & Dm for m in nbmask(adj))


def min_tds_all(adj):
    """all minimum TDSs (as frozensets), by brute force."""
    n = len(adj)
    nb = nbmask(adj)
    for k in range(1, n + 1):
        sols = []
        for D in combinations(range(n), k):
            Dm = sum(1 << v for v in D)
            if all(m & Dm for m in nb):
                sols.append(frozenset(D))
        if sols:
            return k, sols
    raise AssertionError


def gamma_t(adj):
    return min_tds_all(adj)[0]


def c2(adj):
    D2 = {v for v in range(len(adj)) if len(adj[v]) == 2}
    seen, c = set(), 0
    for v in D2:
        if v in seen:
            continue
        c += 1
        st = [v]
        seen.add(v)
        while st:
            x = st.pop()
            for w in adj[x]:
                if w in D2 and w not in seen:
                    seen.add(w)
                    st.append(w)
    return c


def ann(degs):
    ds = sorted(degs)
    tot = sum(ds)
    s = best = 0
    for k, d in enumerate(ds, 1):
        s += d
        if 2 * s <= tot:
            best = k
    return best


def is_path(adj):
    return all(len(a) <= 2 for a in adj)


def eps(adj):
    return 1 if is_path(adj) and len(adj) % 4 == 2 and len(adj) >= 3 else 0


def depths(adj, r, removed=frozenset()):
    d = {r: 0}
    st = [r]
    while st:
        x = st.pop()
        for w in adj[x]:
            if w not in removed and w not in d:
                d[w] = d[x] + 1
                st.append(w)
    return d


# ---------------------------------------------------------------- 1. support bound
def check_support(adj):
    n = len(adj)
    deg = [len(a) for a in adj]
    leaves_of = {v: [w for w in adj[v] if deg[w] == 1] for v in range(n)}
    S = [v for v in range(n) if leaves_of[v]]
    H = [s for s in S if deg[s] != 2]
    s2 = len(S) - len(H)
    count = 0
    for choice in product(*[leaves_of[s] for s in S]):
        f = dict(zip(S, choice))
        R = frozenset(f[h] for h in H)
        assert len(R) == len(H)
        rest = [v for v in range(n) if v not in R]
        for s0 in S:
            for r in adj[s0]:
                if r in R:
                    continue
                d = depths(adj, r, R)
                assert len(d) == n - len(R), "T-R not connected"
                U = [v for v in rest if v not in S]
                K = {v for v in rest if d[v] % 4 in (0, 1)}
                DA = set(S) | {u for u in U if u in K}
                DB = set(S) | {u for u in U if u not in K}
                assert is_tds(adj, DA) and is_tds(adj, DB), ("support colouring", adj, s0, r)
                assert len(DA) + len(DB) == n + s2
                count += 1
    assert count > 0
    return s2


# ---------------------------------------------------------------- 2. paths
def path_adj(n):
    return [[w for w in (v - 1, v + 1) if 0 <= w < n] for v in range(n)]


def path_tds(n):
    q, r = divmod(n, 4)
    x = lambda i: i - 1  # x_i -> index
    D = {x(4 * i + 2) for i in range(q)} | {x(4 * i + 3) for i in range(q)}
    if r == 1:
        D |= {x(4 * q)}
    elif r == 2:
        D |= {x(4 * q), x(4 * q + 1)}
    elif r == 3:
        D |= {x(4 * q + 2), x(4 * q + 3)}
    return D


def gamma_t_path_dp(n):
    # exact DP over states (prev in D, prev dominated, cur in D)
    INF = 10 ** 9
    # state: (cur in D, cur dominated) after processing positions up to cur
    states = {(a, 0): a for a in (0, 1)}
    for i in range(1, n):
        new = {}
        for (a, dom), val in states.items():
            for b in (0, 1):
                if not dom and not b:
                    continue  # x_{i-1} would stay undominated
                key = (b, 1 if a else 0)
                if val + b < new.get(key, INF):
                    new[key] = val + b
        states = new
    return min(v for (a, dom), v in states.items() if dom)


def check_paths():
    for n in range(3, 201):
        D = path_tds(n)
        assert is_tds(path_adj(n), D), n
        q, r = divmod(n, 4)
        assert 2 * len(D) == {0: n, 1: n + 1, 2: n + 2, 3: n + 1}[r]
        g = gamma_t_path_dp(n)
        assert g == n // 2 + (-(-n // 4)) - n // 4, (n, g)
        if n <= 16:
            assert g == gamma_t(path_adj(n))
    return True


# ---------------------------------------------------------------- 3. Appendix A
def delete(adj, R):
    R = set(R)
    keep = [v for v in range(len(adj)) if v not in R]
    idx = {v: i for i, v in enumerate(keep)}
    new = [[idx[w] for w in adj[v] if w not in R] for v in keep]
    assert sum(map(len, new)) == 2 * (len(new) - 1)
    if new:
        assert len(depths(new, 0)) == len(new)
    return new, keep


def longest_paths(adj):
    n = len(adj)
    best, out = 0, []
    for s in range(n):
        d = depths(adj, s)
        m = max(d.values())
        if m < best:
            continue
        if m > best:
            best, out = m, []
        for t in range(n):
            if d[t] == m:
                # reconstruct path s..t
                p = [t]
                while p[-1] != s:
                    p.append(next(w for w in adj[p[-1]] if d[w] == d[p[-1]] - 1))
                out.append(p[::-1])
    return best, out


STATS = {}


def lift_check(adj, case, removed, k, lift, gain_needed=None, exc_claim=None):
    """removed: vertices deleted; lift(D' as set of T-indices) -> TDS of T or raises."""
    n = len(adj)
    Tp, keep = delete(adj, removed)
    n2 = len(Tp)
    assert n2 >= 3, (case, n2)
    g2, sols = min_tds_all(Tp)
    for Dp in sols:
        DT = {keep[i] for i in Dp}
        L = lift(set(DT))
        assert is_tds(adj, L) and len(L) <= len(Dp) + k, (case, adj, sorted(DT), sorted(L))
    C, Cp = c2(adj), c2(Tp)
    gain = (n + C) - (n2 + Cp)
    if not eps(Tp):
        assert gain >= 2 * k, (case, gain, k)
    elif exc_claim is None:
        assert gain >= 2 * k + 1, (case, "gain covers eps(T')")
    else:
        exc_claim(C)  # checks the stated c2(T) / shape
    g = gamma_t(adj)
    assert 2 * g <= n + C + eps(adj)
    assert g <= g2 + k
    key = case + (" [T' exc]" if eps(Tp) else "")
    STATS[key] = STATS.get(key, 0) + 1


def check_appendix(adj):
    n = len(adj)
    deg = [len(a) for a in adj]
    d, paths = longest_paths(adj)
    C = c2(adj)
    if d == 2:
        assert gamma_t(adj) == 2 and 4 <= n + C + eps(adj)
        return "d2"
    if d == 3:
        assert gamma_t(adj) == 2 and n >= 4
        return "d3"
    leaves = lambda v: [w for w in adj[v] if deg[w] == 1]
    case1 = [s for s in range(n) if len(leaves(s)) >= 2]
    if case1:
        for s in case1:
            for x in leaves(s):
                def ex1(Cv, s=s):
                    assert Cv == 1 and n % 4 == 3
                lift_check(adj, "1", [x], 0, lambda D: D, exc_claim=ex1)
        return "1"

    def children(v, p):
        return [w for w in adj[v] if w != p]

    def p2top(y, p):
        return deg[y] == 2 and all(deg[w] == 1 for w in children(y, p))

    def p3top(y, p):
        return deg[y] == 2 and p2top(children(y, p)[0], y)

    done = None
    for P in paths:
        v0, v1, v2, v3 = P[:4]
        ch = children(v2, v3)
        assert deg[v1] == 2 and all(deg[c] == 1 or p2top(c, v2) for c in ch)
        assert sum(deg[c] == 1 for c in ch) <= 1
        tops = [c for c in ch if p2top(c, v2) and c != v1]
        for u1 in tops:
            u0 = children(u1, v2)[0]

            def lift2(D, v0=v0, v1=v1, v2=v2, u1=u1):
                assert v1 in D
                if v2 not in D:
                    assert v0 in D
                    D = (D - {v0}) | {v2}
                return D | {u1}
            lift_check(adj, "2", [u0, u1], 1, lift2)
            done = "2"
    if done:
        return done
    for P in paths:
        v0, v1, v2, v3 = P[:4]
        ch = children(v2, v3)
        lf = [c for c in ch if deg[c] == 1]
        if lf:
            assert sorted(ch) == sorted([v1, lf[0]]) and deg[v2] == 3

            def ex3b(Cv):
                assert Cv == 2 and n % 4 == 0
            lift_check(adj, "3B", [v0, v1], 1, lambda D, v1=v1: D | {v1}, exc_claim=ex3b)
            done = "3B"
    if done:
        return done
    for P in paths:
        assert deg[P[1]] == 2 and deg[P[2]] == 2
        v0, v1, v2, v3, v4 = P[:5]
        if deg[v3] == 2:
            if n == 5 or n == 6:
                assert is_tds(adj, set(P[1:n - 1])) and (n == 5) == (not eps(adj))
                continue
            def ex3ai(Cv, v4=v4):
                if eps(adj):
                    return
                assert deg[v4] == 3 and Cv >= 2
            lift_check(adj, "3A-i", [v0, v1, v2, v3], 2, lambda D, v1=v1, v2=v2: D | {v1, v2},
                       exc_claim=ex3ai)
            continue
        assert C >= 1
        for c in children(v3, v4):
            if c == v2:
                continue
            if deg[c] == 1:
                def liftA(D, v1=v1, v2=v2, v3=v3):
                    assert v2 in D
                    if v3 not in D:
                        assert v1 in D
                        D = (D - {v1}) | {v3}
                    return D | {v1}

                def exA(Cv):
                    assert Cv == 2 and n % 4 == 0
                lift_check(adj, "3A-ii-alpha", [v0, c], 1, liftA, exc_claim=exA)
            elif p3top(c, v3):
                u1 = children(c, v3)[0]
                u0 = children(u1, c)[0]

                def exB(Cv):
                    assert Cv == 3 and n % 4 == 1
                lift_check(adj, "3A-ii-beta", [u0, u1, c], 2,
                           lambda D, u1=u1, c=c: D | {u1, c}, exc_claim=exB)
            else:
                assert p2top(c, v3), "classification of children of v3"

                def exG(Cv):
                    assert Cv == 3 and n % 4 == 1
                lift_check(adj, "3A-ii-gamma", [v0, v1, v2], 2,
                           lambda D, v1=v1, v2=v2: D | {v1, v2}, exc_claim=exG)
    return "3A"


# ---------------------------------------------------------------- 4. complement, sharpness
def check_misc(adj):
    n = len(adj)
    deg = [len(a) for a in adj]
    dbar = [n - 1 - x for x in deg]
    ell = deg.count(1)
    Ab, A = ann(dbar), ann(deg)
    assert Ab == n // 2 + (1 if n % 2 and ell >= (n - 1) // 2 else 0)
    assert n // 2 <= Ab <= A
    g, C = gamma_t(adj), c2(adj)
    D2 = any(x == 2 for x in deg)
    assert g <= Ab + (C + 1) // 2 and g <= n // 2 + (C + 1) // 2
    if n % 2 == 0 and not eps(adj) and D2:
        assert (g == Ab + (C + 1) // 2) == (2 * g == n + C), "sharp (d)"
    return g, C, Ab


def main():
    nmax = int(sys.argv[1])
    T = all_trees(nmax)
    A000055 = [1, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320]
    assert check_paths()
    for n in range(3, nmax + 1):
        assert len(T[n]) == A000055[n]
        for adj in T[n]:
            check_support(adj)
            check_misc(adj)
            check_appendix(adj)
        print(n, len(T[n]), "ok", flush=True)
    # Prop. sharp (a)-(c) on paths, spider example
    for k in range(1, 4):
        P = path_adj(4 * k + 2)
        assert gamma_t(P) == 2 * k + 2 == ann([len(P) - 1 - len(a) for a in P]) + 1
    for m in range(3, 8):
        P = path_adj(2 * m + 1)
        Ab = ann([len(P) - 1 - len(a) for a in P])
        assert gamma_t(P) == m + 1 == Ab + 1
    for m in (1, 2):
        P = path_adj(2 * m + 1)
        Ab = ann([len(P) - 1 - len(a) for a in P])
        print("P_%d: gamma_t=%d, A(Pbar)+1=%d (equality fails, as m>=3 requires)" % (2 * m + 1, gamma_t(P), Ab + 1))
    sp = [[1, 4, 7], [0, 2], [1, 3], [2], [0, 5], [4, 6], [5], [0, 8], [7]]
    g, C, Ab = check_misc(sp)
    print("spider 3,3,2: n=9 gamma_t=%d c2=%d A(Tbar)=%d" % (g, C, Ab))
    assert (g, C, Ab) == (6, 3, 4)
    print("appendix case instances checked:", dict(sorted(STATS.items())))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
