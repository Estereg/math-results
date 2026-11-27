"""Referee: independent Krylov certificate for A400778 rows n=2..6 using mirror_ref.DP."""
import sys, time
from mirror_ref import rows_T

PRIMES = [(1 << 61) - 1, (1 << 89) - 1, (1 << 107) - 1, (1 << 127) - 1]

CONJ = {  # n: (coeffs q_1..q_r, k0)
    4: ([64, -512], 4),
    5: ([256, -11776, 65536, -65536], 6),
    6: ([1024, -237568, 12582912, -150994944], 6),
}

def bfile(path):
    T = {}
    vals = [int(l.split()[1]) for l in open(path) if l.strip() and not l.startswith('#')]
    i = 0; d = 1
    while i < len(vals):
        for j in range(d):   # antidiagonal d: (n,k) with n+k=d+1; order n=1..d (symmetric anyway)
            if i < len(vals):
                T[(j + 1, d - j)] = vals[i]; i += 1
        d += 1
    return T

def relation_mod(vecs, p):
    """vecs: list of lists (ints). Find smallest D with vecs[D] in span(vecs[:D]) mod p; return (D, c)
    with sum_{j<=D} c_j vecs[j] = 0 mod p, c_D = 1."""
    basis = []  # (pivot index, reduced vector, combo coefficients)
    for j, v in enumerate(vecs):
        v = [x % p for x in v]
        combo = [0] * len(vecs); combo[j] = 1
        for piv, b, cb in basis:
            f = v[piv]
            if f:
                v = [(x - f * y) % p for x, y in zip(v, b)]
                combo = [(x - f * y) % p for x, y in zip(combo, cb)]
        piv = next((i for i, x in enumerate(v) if x), None)
        if piv is None:
            return j, combo[:j + 1]
        inv = pow(v[piv], p - 2, p)
        v = [x * inv % p for x in v]
        combo = [x * inv % p for x in combo]
        basis.append((piv, v, combo))
    return None, None

def crt(res, mods):
    x, m = 0, 1
    for r, p in zip(res, mods):
        t = ((r - x) * pow(m, -1, p)) % p
        x += m * t; m *= p
    if x > m // 2: x -= m
    return x

def main(n, K):
    t0 = time.time()
    T, ws = rows_T(n, K)
    print(f'n={n}: T(n,1..{K}) computed in {time.time()-t0:.0f}s; states seen: {len(set().union(*[set(w) for w in ws]))}', flush=True)
    bf = bfile('dl/b400778.txt')
    cmp = [(k, T[k - 1], bf[(n, k)]) for k in range(1, K + 1) if (n, k) in bf]
    print('  b-file comparison:', len(cmp), 'entries, mismatches:', [c for c in cmp if c[1] != c[2]])
    keys = sorted(set().union(*[set(w) for w in ws]))
    vecs = [[w.get(s, 0) for s in keys] for w in ws]
    sols = []
    D = None
    for p in PRIMES:
        d, c = relation_mod(vecs, p)
        if D is None: D = d
        assert d == D, (d, D)
        sols.append(c)
    assert D is not None, 'increase K'
    c = [crt([s[j] for s in sols[:3]], PRIMES[:3]) for j in range(D + 1)]
    c4 = [crt([s[j] for s in sols[:4]], PRIMES[:4]) for j in range(D + 1)]
    assert c == c4, 'CRT not stable'
    exact = all(sum(c[j] * vecs[j][i] for j in range(D + 1)) == 0 for i in range(len(keys)))
    print(f'  Krylov dim D={D}; integer relation c={c}; c_D={c[D]}; exact on all {len(keys)} coords: {exact}')
    # the relation must also hold shifted (consistency; implied by linearity)
    for s in range(1, K - D):
        assert all(sum(c[j] * vecs[j + s][i] for j in range(D + 1)) == 0 for i in range(len(keys)))
    # scalar recurrence consequence
    assert all(sum(c[j] * T[k + j] for j in range(D + 1)) == 0 for k in range(K - D))
    if n == 2:
        print('  T(2,k)==4^(k-1) for k<=', K, all(T[k - 1] == 4 ** (k - 1) for k in range(1, K + 1)))
    if n == 3:
        a = [0, 1]
        while len(a) <= K: a.append(4 * a[-1] - a[-2])
        print('  T(3,k)==4^(k-1)*A001353(k) for k<=', K, all(T[k - 1] == 4 ** (k - 1) * a[k] for k in range(1, K + 1)))
    if n in CONJ:
        q, k0 = CONJ[n]
        r = len(q)
        res = {k: T[k - 1] - sum(q[i] * T[k - 2 - i] for i in range(r)) for k in range(r + 1, K + 1)}
        need = list(range(k0, k0 + D))
        assert need[-1] <= K
        print(f'  residuals k={k0}..{k0+D-1} all zero: {all(res[k]==0 for k in need)}; all computed k>={k0} zero: {all(res[k]==0 for k in res if k>=k0)}')
        print('  residuals before k0:', {k: res[k] for k in res if k < k0})
    print('  T:', T[:8], flush=True)
    return T, c

if __name__ == '__main__':
    for a in sys.argv[1:]:
        n, K = map(int, a.split(':'))
        main(n, K)
