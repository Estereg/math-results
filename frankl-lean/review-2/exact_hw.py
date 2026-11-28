"""Exact rational certificates for HW on small union-closed families (review-2, independent of checks/hw.py).

For each family F (bitset over subsets of [n]) we look for a rational probability vector w on [n] with
    sum_{A in V} (2 w(A) - 1) >= 0   for every up-set V of (F, subset),
and verify it EXACTLY: min over up-sets of sum_{A in V} c(A), c(A) = 2w(A) - 1, is computed as a
max-weight-closure problem by an integer max-flow (Dinic) after clearing denominators.

Candidate w, in order: uniform on a member of size 1 or 2 (Poonen-type local certificate), uniform on a
minimal nonempty member, then the floating LP optimum (own formulation, scipy/HiGHS) rounded with
increasing denominators.  A family is reported only if no candidate verifies.

Usage: exact_hw.py FILE n PART NPARTS      (FILE: raw uint64 bitsets, as written by checks/enum*.cpp)
"""
import sys
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog


def members(f, n):
    return [m for m in range(1 << n) if (f >> m) & 1]


def covers(F):
    out = []
    for a in F:
        ups = [b for b in F if b != a and (a & b) == a]
        for b in ups:
            if not any(c != b and (c & b) == c for c in ups):
                out.append((a, b))
    return out


class Dinic:
    def __init__(self, n):
        self.n = n
        self.g = [[] for _ in range(n)]

    def add(self, u, v, c):
        self.g[u].append([v, c, len(self.g[v])])
        self.g[v].append([u, 0, len(self.g[u]) - 1])

    def maxflow(self, s, t):
        flow = 0
        INF = float("inf")
        while True:
            level = [-1] * self.n
            level[s] = 0
            q = [s]
            for u in q:
                for v, c, _ in self.g[u]:
                    if c > 0 and level[v] < 0:
                        level[v] = level[u] + 1
                        q.append(v)
            if level[t] < 0:
                return flow
            it = [0] * self.n

            def dfs(u, f):
                if u == t:
                    return f
                while it[u] < len(self.g[u]):
                    e = self.g[u][it[u]]
                    v, c, r = e
                    if c > 0 and level[v] == level[u] + 1:
                        d = dfs(v, min(f, c))
                        if d > 0:
                            e[1] -= d
                            self.g[v][r][1] += d
                            return d
                    it[u] += 1
                return 0

            while True:
                f = dfs(s, INF)
                if f == 0:
                    break
                flow += f


def min_upset_sum(F, cov, c):
    """min over up-sets V of sum_{A in V} c(A), c rational. Exact."""
    L = 1
    for v in c.values():
        L = lcm(L, v.denominator)
    p = {a: int(-c[a] * L) for a in F}  # profit of putting a in the closure
    idx = {a: i for i, a in enumerate(F)}
    s, t = len(F), len(F) + 1
    D = Dinic(len(F) + 2)
    big = sum(abs(x) for x in p.values()) + 1
    pos = 0
    for a in F:
        if p[a] > 0:
            D.add(s, idx[a], p[a])
            pos += p[a]
        elif p[a] < 0:
            D.add(idx[a], t, -p[a])
    for a, b in cov:  # a in V => b in V
        D.add(idx[a], idx[b], big)
    maxclosure = pos - D.maxflow(s, t)
    return Fraction(-maxclosure, L)


def lp_w(F, cov, n):
    idx = {a: i for i, a in enumerate(F)}
    ne = len(cov)
    nv = n + ne + 1
    cvec = np.zeros(nv)
    cvec[-1] = -1
    A = np.zeros((len(F), nv))
    b = -np.ones(len(F))
    for a, i in idx.items():
        for x in range(n):
            if (a >> x) & 1:
                A[i, x] = -2
        A[i, -1] = 1
    for e, (a, bb) in enumerate(cov):
        A[idx[a], n + e] -= 1
        A[idx[bb], n + e] += 1
    Aeq = np.zeros((1, nv))
    Aeq[0, :n] = 1
    res = linprog(cvec, A_ub=A, b_ub=b, A_eq=Aeq, b_eq=[1],
                  bounds=[(0, None)] * (n + ne) + [(None, None)], method="highs")
    return (res.x[:n], -res.fun) if res.status == 0 else (None, None)


def uniform_on(X, n):
    k = bin(X).count("1")
    return [Fraction(1, k) if (X >> x) & 1 else Fraction(0) for x in range(n)]


def rationalize(wf, D):
    w = [Fraction(max(0.0, float(v))).limit_denominator(D) for v in wf]
    s = sum(w)
    if s == 0:
        return None
    return [v / s for v in w]


def certify(F, n):
    cov = covers(F)

    def ok(w):
        c = {a: 2 * sum(w[x] for x in range(n) if (a >> x) & 1) - 1 for a in F}
        return min_upset_sum(F, cov, c) >= 0

    ne = [a for a in F if a]
    small = [a for a in ne if bin(a).count("1") <= 2]
    if small:
        w = uniform_on(small[0], n)
        return ("local", w) if ok(w) else ("LOCAL-FAIL", w)  # must never fail (Prop. small)
    minimal = [a for a in ne if not any(b != a and (b & a) == b for b in ne)]
    for X in minimal:
        w = uniform_on(X, n)
        if ok(w):
            return ("minimal", w)
    wf, t = lp_w(F, cov, n)
    if wf is None:
        return ("LP-FAIL", None)
    for D in (2, 3, 4, 6, 8, 12, 24, 60, 120, 840, 10**4, 10**6, 10**9):
        w = rationalize(wf, D)
        if w is not None and ok(w):
            return ("lp", w)
    return ("NOCERT", (wf, t))


if __name__ == "__main__":
    fn, n, part, nparts = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    fams = np.fromfile(fn, dtype=np.uint64)
    stats = {}
    for i in range(part, len(fams), nparts):
        F = members(int(fams[i]), n)
        if not any(F[j] for j in range(len(F))):
            continue  # {∅}: trivial family
        kind, w = certify(F, n)
        stats[kind] = stats.get(kind, 0) + 1
        if kind in ("LOCAL-FAIL", "LP-FAIL", "NOCERT"):
            print("PROBLEM", kind, F, w, flush=True)
    print("part", part, "stats", stats, flush=True)
