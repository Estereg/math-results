#!/usr/bin/env python3
"""Review-2 independent exact checks (stdlib only, Fractions / integers).

Run:  python3 -I r2_exact.py   (from any directory)

Written from scratch for the second referee report; it does not import or copy the
repository's verify/ or liu/ scripts.  Bivariate power series are dicts {(i,j): Fraction}
truncated at degree N in each variable.
"""
from fractions import Fraction as Fr
from math import comb, factorial, ceil
import sys

N = 42  # truncation degree per variable


def mul(p, q, N=N):
    r = {}
    for (a, b), c in p.items():
        for (d, e), g in q.items():
            i, j = a + d, b + e
            if i <= N and j <= N:
                r[(i, j)] = r.get((i, j), 0) + c * g
    return {k: v for k, v in r.items() if v != 0}


def add(p, q, s=1):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + s * v
    return {k: v for k, v in r.items() if v != 0}


def scal(p, s):
    return {k: s * v for k, v in p.items()}


X = {(1, 0): Fr(1)}
Y = {(0, 1): Fr(1)}
ONE = {(0, 0): Fr(1)}
# I = xy(1 + (1-x)(1-y)) = 2xy - x^2 y - x y^2 + x^2 y^2
I = {(1, 1): Fr(2), (2, 1): Fr(-1), (1, 2): Fr(-1), (2, 2): Fr(1)}
FF = {(1, 1): Fr(1), (2, 1): Fr(-1), (1, 2): Fr(-1), (2, 2): Fr(1)}  # f(x)f(y)
U = {(1, 0): Fr(1, 2), (0, 1): Fr(1, 2), (1, 1): Fr(-1, 2)}            # (x+y-xy)/2


def log1m(p, kmax):
    """log(1 - p) = -sum p^k / k, p without constant term."""
    r, pk = {}, dict(ONE)
    for k in range(1, kmax + 1):
        pk = mul(pk, p)
        if not pk:
            break
        r = add(r, scal(pk, Fr(-1, k)))
    return r


def ldl_pivots(A):
    n = len(A)
    A = [row[:] for row in A]
    piv = []
    for k in range(n):
        p = A[k][k]
        piv.append(p)
        if p == 0:
            return piv
        for i in range(k + 1, n):
            f = A[i][k] / p
            for j in range(k + 1, n):
                A[i][j] -= f * A[k][j]
    return piv


out = []


def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s)
    sys.stdout.flush()


# ---------------------------------------------------------------- 1. W by the p-route
# F(a,b) = phi((1-a)(1-b)) = phi(1-p), p = a+b-ab.  phi(1-p) = (2-p)log(2-p) - (1-p);
# rational part of [p^j] for j >= 2 is 2^{1-j}/(j(j-1)); p^0, p^1 only feed monomials of degree <= 1 in a or b.
def W_p(m, n):
    s = Fr(0)
    for i3 in range(0, min(m, n) + 1):
        i1, i2 = m - i3, n - i3
        j = i1 + i2 + i3
        if j < 2:
            continue
        mult = factorial(j) // (factorial(i1) * factorial(i2) * factorial(i3))
        s += Fr((-1) ** i3 * mult, 1) * Fr(2, 2 ** j) / (j * (j - 1))
    return s


def W_closed(m, n):  # paper's closed form (m >= 2)
    s = Fr(0)
    for i in range(0, min(m, n) + 1):
        s += Fr((-1) ** i * comb(m, i) * comb(n - i + m - 2, n - i), 2 ** (n - i + m - 1))
    return s / (m * (m - 1))


bad = [(m, n) for m in range(2, 45) for n in range(0, 45) if W_p(m, n) != W_closed(m, n)]
say('1. W: p-route vs paper closed form, 2<=m<45, 0<=n<45: mismatches =', len(bad))
say('   W22, W23, W33 =', W_p(2, 2), W_p(2, 3), W_p(3, 3))

# decay claim |W_mn| <= 2 (12/17)^(m-2) (5/7)^(n-2), and max ratio vs theta^(m+n-4)
th, ka = Fr(5, 7), Fr(12, 17)
viol = [(m, n) for m in range(2, 61) for n in range(2, 61)
        if abs(W_p(m, n)) > 2 * ka ** (m - 2) * th ** (n - 2)]
mx = max(((abs(W_p(m, n)) / th ** (m + n - 4), (m, n)) for m in range(2, 61) for n in range(2, 61)))
say('   decay bound violations (2<=m,n<=60):', len(viol), '; max |W|/theta^(m+n-4) =', float(mx[0]), 'at', mx[1])

# ---------------------------------------------------------------- 2. head LDL
D = lambda m: Fr(1, m * (m + 1))
H = [[(D(m) / 2 if m == n else 0) + W_p(m, n) for n in range(2, 40)] for m in range(2, 40)]
assert all(H[i][j] == H[j][i] for i in range(38) for j in range(38))
piv = ldl_pivots(H)
say('2. head (1/2)D+W, m,n in 2..39: all 38 pivots > 0:', all(p > 0 for p in piv),
    '; min m(m+1)*pivot =', float(min((m * (m + 1)) * p for m, p in zip(range(2, 40), piv))))
# same with D instead of D/2 and with smaller heads (where does positivity of (1/2)D+W start?)
for L in (27, 28, 29, 30):
    Hs = [[(D(m) / 2 if m == n else 0) + W_p(m, n) for n in range(2, L)] for m in range(2, L)]
    say('   head size', L - 2, '(m<', L, '): pd =', all(p > 0 for p in ldl_pivots(Hs)))

# Lean's integer matrix B(m,n) = c_m c_n H_mn with c_m = m(m-1)(m+1)2^m
def choose_lean(n, k):
    return factorial(n) // (factorial(k) * factorial(n - k)) if k <= n else 0


def Nmn(m, n):
    acc = 0
    for i in range(min(m, n) + 1):
        acc += (1 if i % 2 == 0 else -1) * (choose_lean(m, i) * choose_lean(n - i + m - 2, n - i) * 2 ** i)
    return acc


def B(m, n):
    v = 2 * ((m + 1) * (n - 1) * n * (n + 1)) * Nmn(m, n)
    if m == n:
        v += m * (m - 1) ** 2 * (m + 1) * 2 ** (2 * m - 1)
    return v


cc = lambda m: m * (m - 1) * (m + 1) * 2 ** m
okB = all(Fr(B(m, n)) == cc(m) * cc(n) * H[m - 2][n - 2] for m in range(2, 40) for n in range(2, 40))
say('   Lean B(m,n) == c_m c_n H_mn on 2..39:', okB)

# Lean head_row_num: 7 k^(m-2) th^38 + 34/5 k^38 th^(m-2) <= D_m/50, m = 2..39
okrow = all(7 * ka ** (m - 2) * th ** 38 + Fr(34, 5) * ka ** 38 * th ** (m - 2) <= D(m) / 50 for m in range(2, 40))
say('   head_row_num inequality, m=2..39:', okrow)

# ---------------------------------------------------------------- 3. tail constants of the paper (Lemma tail)
x0 = th ** 2


def S_tail(K, terms=4000):
    return sum(Fr(n * (n + 1)) * x0 ** n for n in range(K, K + terms))


S2_closed = 2 * x0 / (1 - x0) ** 3
S40_ub = Fr(28, 13) * 1640 * x0 ** 40
say('3. S(2) <= 2x0/(1-x0)^3 =', float(S2_closed), '=120050/13824:', S2_closed == Fr(120050, 13824))
S40_partial = sum(Fr(n * (n + 1)) * x0 ** n for n in range(40, 400))
say('   S(40) partial(40..399) =', float(S40_partial), '<= bound', float(S40_ub), S40_partial <= S40_ub)
e1 = 4 * th ** -8 * S2_closed * S40_ub
e2 = 4 * th ** -8 * S40_ub ** 2
say('   eps1^2 <=', float(e1), '(<4e-6:', e1 < Fr(4, 10 ** 6), ')  eps2^2 <=', float(e2), '(<1e-14:', e2 < Fr(1, 10 ** 14), ')')
say('   gluing needs eps1 <= 1/100 and eps1+eps2 <= 51/100:', e1 <= Fr(1, 10 ** 4))

# contraction lemma constants
rho = Fr(49, 25)
say('   15926/625 == 4+9rho+rho^2:', Fr(15926, 625) == 4 + 9 * rho + rho ** 2,
    '; 15926/225 < 81:', Fr(15926, 225) < 81, '; 9*k*th^2/2 =', 9 * ka * th ** 2 / 2,
    '; 6/5-3/7*rho =', Fr(6, 5) - Fr(3, 7) * rho, '; 1428/5-1020/7*rho =', Fr(1428, 5) - Fr(1020, 7) * rho)

# ---------------------------------------------------------------- 4. Omega brute force and Theorem C
NN = 41
LOGU = log1m(U, 2 * NN)  # u has degree-1 terms: u^k reaches x^m y^n for k <= m+n
GI = {}
Ik = dict(ONE)
for k in range(1, NN + 1):
    Ik = mul(Ik, I, NN)
    if k >= 2:
        GI = add(GI, scal(Ik, Fr(1, k * (k - 1))))
# (1-I)log(1-I) = G(I) - I
Omega = add(mul(I, LOGU, NN), add(GI, scal(I, -1)))
O = lambda m, n: Omega.get((m, n), Fr(0))
say('4. O22, O33, O34, O44 =', O(2, 2), O(3, 3), O(3, 4), O(4, 4))
# identity O_mn = W_{m-1,n-1} + delta/(m(m-1)) + P_mn, P = Gram part of G(I)
def P_gram(m, n):
    s = Fr(0)
    for k in range(2, min(m, n) + 1):
        for i in range(1, k + 1):
            # [x^m] x^k (1-x)^i = (-1)^(m-k) C(i, m-k)
            gm = (-1) ** (m - k) * comb(i, m - k) if 0 <= m - k <= i else 0
            gn = (-1) ** (n - k) * comb(i, n - k) if 0 <= n - k <= i else 0
            s += Fr(comb(k, i), k * (k - 1)) * gm * gn
    return s


badO = [(m, n) for m in range(3, NN + 1) for n in range(3, NN + 1)
        if O(m, n) != W_p(m - 1, n - 1) + (Fr(1, m * (m - 1)) if m == n else 0) + P_gram(m, n)]
say('   O = W(shift)+diag+Gram for 3<=m,n<=41: mismatches =', len(badO))
for L in (10, 20, 29, 41):
    Os = [[O(m, n) for n in range(3, L + 1)] for m in range(3, L + 1)]
    pv = ldl_pivots(Os)
    say('   [O]_{3..%d} pd: %s' % (L, all(p > 0 for p in pv)))
    Os2 = [[O(m, n) for n in range(2, L + 1)] for m in range(2, L + 1)]
    say('   [O]_{2..%d} pd: %s' % (L, all(p > 0 for p in ldl_pivots(Os2))))
say('   [x^n y^n] G(I) for n=10,20,30,40:', ['%.3g' % float(GI.get((n, n), 0)) for n in (10, 20, 30, 40)])

# ---------------------------------------------------------------- 5. Liu's (79) and (80)
def liu79(m, n):
    s = Fr(0)
    for k in range(max(m, n), m + n + 1):
        s += Fr((-1) ** (m + n - k) * comb(k, k - n) * comb(n, k - m), k * 2 ** k)
    return -s


def C0(a, b):  # binomial, zero outside range (Matlab nchoosek would error; ranges keep args valid)
    return comb(a, b) if 0 <= b <= a else 0


def liu80(m, n):
    s = Fr(0)
    for k in range(ceil(max(m, n) / 2), min(m, n) + 1):
        inner = 0
        for d in range(max(m + n - 3 * k, 0), min(m, n) - k + 1):
            inner += C0(k, d + 3 * k - m - n) * C0(m + n - d - 2 * k, m - k - d) * C0(n - k, d)
        s += Fr(inner, k)
    return (-1) ** (m + n + 1) * s


LOGI = log1m(I, 16)
LOGFF = log1m(FF, 16)
r79 = sum(liu79(m, n) != LOGU.get((m, n), 0) for m in range(1, 16) for n in range(1, 16))
r80I = sum(liu80(m, n) != LOGI.get((m, n), 0) for m in range(1, 16) for n in range(1, 16))
r80F = sum(liu80(m, n) != LOGFF.get((m, n), 0) for m in range(1, 16) for n in range(1, 16))
say('5. (79) vs log(1-(x+y-xy)/2), 1<=m,n<=15: mismatches', r79)
say('   (80) vs log(1-I): mismatches', r80I, '/225 ; (80) vs log(1-f(x)f(y)): mismatches', r80F,
    '; (80)(1,1) =', liu80(1, 1), 'true [xy]log(1-I) =', LOGI.get((1, 1)))

# Liu's frankl7.m matrix: coefficients of I log(1-u) + (1-I) * L80 with L80 = series given by (80)
Dim = 27
L80 = {(m, n): liu80(m, n) for m in range(1, Dim + 1) for n in range(1, Dim + 1)}
code = add(mul(I, LOGU, Dim + 2), mul(add(ONE, scal(I, -1)), L80, Dim + 2))
Oc = lambda m, n: code.get((m, n), Fr(0))
diff = sum(Oc(m, n) != O(m, n) for m in range(3, Dim + 1) for n in range(3, Dim + 1))
Ocs = [[Oc(m, n) for n in range(3, Dim + 1)] for m in range(3, Dim + 1)]
say('   frankl7.m-type matrix, m,n in 3..27: entries differing from true O =', diff, '/', (Dim - 2) ** 2,
    '; pd =', all(p > 0 for p in ldl_pivots(Ocs)))

# ---------------------------------------------------------------- 6. divergence: real root of t^3-t^2+t+1
c = lambda t: t ** 3 - t ** 2 + t + 1
say('6. cubic(-11/20) =', c(Fr(-11, 20)), '< 0 <', c(Fr(-27, 50)), '= cubic(-27/50);',
    'discriminant =', 18 * 1 * (-1) * 1 * 1 - 4 * (-1) ** 3 * 1 + (-1) ** 2 * 1 ** 2 - 4 * 1 * 1 ** 3 - 27 * 1 ** 2 * 1 ** 2)
