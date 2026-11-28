#!/usr/bin/env python3
"""Replays, move by move, the human proof of the adjacent-transposition lemma (PROOF.md section 6,
reproduced as Lemma 6.1 in papers/kazazi/kazazi-backbite.tex) on random graphs with min degree >= n/2.

Lemma.  delta(F) >= n/2, X = (A, a, v, w, b, B) a Hamiltonian path (A, B possibly empty), a ~ w, v ~ b.
Then X ~ X' = (A, a, w, v, b, B).

The script builds X, picks the case of the proof that applies (ends adjacent; Ore crossing inside A or
B; crossing at (a,v); at (v,w); at (w,b)) and executes exactly the moves written in the proof, checking
that each one is a legal backbite of F (rotations are expanded into backbites), and that the chain
ends at X' (up to reversal).
"""
import random, sys


def is_ham(F, p):
    return len(set(p)) == len(F) and all(p[i + 1] in F[p[i]] for i in range(len(p) - 1))


def backbite_front(F, p, k):
    """backbite at p[0] with target p[k] (0-based, k >= 2)"""
    assert k >= 2 and p[k] in F[p[0]], 'illegal backbite'
    q = p[:k][::-1] + p[k:]
    assert is_ham(F, q)
    return q


def backbite_back(F, p, k):
    """backbite at p[-1] with target p[k] (k <= n-3)"""
    return backbite_front(F, p[::-1], len(p) - 1 - k)[::-1]


def bb_to(F, p, end, y):
    """backbite at the end `end` with target y; if y is the path-neighbour of that end the written
    step is the identity (this happens when A or B is empty) and p is returned unchanged."""
    if (end == p[0] and p[1] == y) or (end == p[-1] and p[-2] == y):
        return p
    if end == p[0]:
        return backbite_front(F, p, p.index(y))
    assert end == p[-1]
    return backbite_back(F, p, p.index(y))


def rotate_to(F, p, first):
    """rotation (F2) along the cycle p + {p[-1], p[0]}: returns the cut starting at `first`,
    in the direction of p, as a sequence of genuine backbites."""
    assert p[-1] in F[p[0]]
    q = list(p)
    while q[0] != first:
        q = backbite_back(F, q, 0)[::-1]       # (w1..wn) -> (w1, wn, ..., w2) -> reversed (w2..wn, w1)
        q = q if q[-1] in F[q[0]] else None
        assert q is not None
    return q


def same(p, q):
    return p == q or p == q[::-1]


def random_dirac(n, rng):
    while True:
        F = {i: set() for i in range(n)}
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.55:
                    F[i].add(j); F[j].add(i)
        # repair degrees
        for i in range(n):
            while 2 * len(F[i]) < n:
                j = rng.choice([x for x in range(n) if x != i and x not in F[i]])
                F[i].add(j); F[j].add(i)
        return F


def ham_paths_with_pattern(F, rng, tries=20000):
    n = len(F)
    for _ in range(tries):
        p = list(range(n)); rng.shuffle(p)
        # random greedy path with restarts
        start = p[0]; path = [start]; seen = {start}
        while len(path) < n:
            c = [x for x in F[path[-1]] if x not in seen]
            if not c: break
            x = rng.choice(c); path.append(x); seen.add(x)
        if len(path) < n: continue
        i = rng.randrange(0, n - 3)
        a, v, w, b = path[i:i + 4]
        if w in F[a] and b in F[v]:
            return path, i
    return None


def proof(F, X, i):
    a, v, w, b = X[i:i + 4]
    Xp = X[:i + 1] + [w, v] + X[i + 3:]
    s, t = X[0], X[-1]

    def ends_adjacent(Z, Zp):
        # Z = (.., a, v, w, b, ..) with Z[0] ~ Z[-1]; Zp the same with v, w exchanged.
        # cut the cycle at (a, v): path (v, w, b, .., a); backbite at a with target w.
        a_, v_, w_, b_ = a, v, w, b
        if Z.index(v_) != Z.index(a_) + 1:          # pattern reversed in Z: rename
            a_, v_, w_, b_ = b, w, v, a
        Z1 = rotate_to(F, Z, v_)                    # (v, w, b, ..., a)
        assert Z1[-1] == a_ and Z1[1] == w_
        Z2 = bb_to(F, Z1, a_, w_)                   # (v, w, a, ..., b)
        assert Z2[-1] == b_ and b_ in F[Z2[0]]
        Z3 = rotate_to(F, Z2, Zp[0])
        return same(Z3, Zp) or same(rotate_to(F, Z2[::-1], Zp[0]), Zp)

    if t in F[s]:
        return 'ends', ends_adjacent(X, Xp)
    # Ore crossing of the two ends
    for k in range(1, len(X) - 2):
        x, xp = X[k], X[k + 1]
        if xp in F[s] and x in F[t]:
            if (x, xp) == (a, v):
                Z = bb_to(F, X, s, v)                      # (a, A^R, v, w, b, B)
                Z = rotate_to(F, Z, b)                     # (b, B, a, A^R, v, w)
                Z = bb_to(F, Z, b, v)                      # (A, a, B^R, b, v, w)
                Z = bb_to(F, Z, w, a)                      # (A, a, w, v, b, B)
                return 'av', same(Z, Xp)
            if (x, xp) == (w, b):                          # mirror image of the previous case
                Xr, Xpr = X[::-1], Xp[::-1]
                Z = bb_to(F, Xr, t, w)
                Z = rotate_to(F, Z, a)
                Z = bb_to(F, Z, a, w)
                Z = bb_to(F, Z, v, b)
                return 'wb', same(Z, Xpr)
            if (x, xp) == (v, w):
                Z = bb_to(F, X, s, w)                      # (v, a, A^R, w, b, B)
                Z = rotate_to(F, Z, a)                     # (a, A^R, w, b, B, v)
                Z = bb_to(F, Z, a, w)                      # (A, a, w, b, B, v)
                Z = bb_to(F, Z, v, w)                      # (A, a, w, v, B^R, b)
                if Z[-1] == b and len(Z) - 1 - Z.index(v) >= 2:
                    Z = bb_to(F, Z, b, v)                  # (A, a, w, v, b, B)
                return 'vw', same(Z, Xp)
            # crossing inside A (x' may be a) or inside B (x may be b)
            Z = bb_to(F, X, s, xp)
            Zp = bb_to(F, Xp, s, xp)
            return 'outside', ends_adjacent(Z, Zp)
    raise AssertionError('Lemma 1 failed: graph is not Dirac?')


def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    stats = {}
    for trial in range(4000):
        n = rng.randrange(6, 15)
        F = random_dirac(n, rng)
        r = ham_paths_with_pattern(F, rng)
        if r is None: continue
        X, i = r
        case, ok = proof(F, X, i)
        if not ok:
            print('FAILED', case, n, X, i); sys.exit(1)
        stats[case] = stats.get(case, 0) + 1
    print('all replays succeeded; cases:', stats)


if __name__ == '__main__':
    main()
