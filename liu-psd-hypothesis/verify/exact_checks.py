"""Exact checks for VERIFICATION.md.  Standard library only; imports nothing from ../liu, ../referee or ../../lean.

Run:  python3 -I exact_checks.py

Notation (see VERIFICATION.md):  phi(q) = (1+q)log(1+q) - q,  F(a,b) = phi((1-a)(1-b)),
W_mn = [a^m b^n] F  (m,n >= 2),  D_m = 1/(m(m+1)).

 A  W by three independent routes:
    A1 the recursion used in the Lean development (lean/Liu/Coeff.lean):
         t^(1) = (1,-1,0,...),  2 t^(m+1)_n - t^(m+1)_{n-1} = t^(m)_n - t^(m)_{n-1},  W_mn = t^(m)_n / (m(m-1));
    A2 the PDE  (2-a-b+ab) F_aa = (1-b)^2  as a 2-D recurrence for U_mn = (m+2)(m+1) W_{m+2,n};
    A3 brute-force bivariate expansion of  sum_k p^k / (2^(k-1) k (k-1)),  p = a+b-ab  (= F minus terms of degree <= 1 in a or b).
 B  head ((1/2) D_m delta_mn + W_mn)_{2<=m,n<40}: symmetric, exact LDL^T, all pivots > 0.
 C  the integer matrix of lean/LiuHead.lean, rebuilt from A1 as c_m c_n (head entry), c_m = m(m-1)(m+1)2^m,
    and a hash of it (compare with `#eval` in lean/Liu/Audit.lean); also the LiuHead closed sum Nmn against A1.
 D  constants of the Lean tail proof: (t^(m)_n)^2 rho^n <= (15926/225) kappa^(2(m-1)), rho = 49/25, kappa = 12/17,
    checked for m,n < 120; and the row-sum conditions R_k <= D_k (k >= 40), R_k <= D_k/2 (k < 40) with the
    pointwise bound |W_mn| <= (9/2) kappa^(m-1) (5/7)^n.
 E  Liu's matrix O (coefficients of the integrand of (78)) and the identity O_mn = W_{m-1,n-1} + delta/(m(m-1)) + Gram_mn.
 F  Liu's printed formula (80) against the true coefficients of log(1-I).
"""
from fractions import Fraction as Fr
from math import comb
import hashlib

L = 40
DEG = 44

# ---------------- A1: recursion
def t_table(M, N):
    t = {1: [Fr(1), Fr(-1)] + [Fr(0)] * (N - 1)}
    for m in range(1, M):
        prev, s = t[m], []
        for n in range(N + 1):
            sm1 = s[n - 1] if n else Fr(0)
            tm1 = prev[n - 1] if n else Fr(0)
            s.append((sm1 + prev[n] - tm1) / 2)
        t[m + 1] = s
    return t

T = t_table(DEG + 1, DEG + 1)
W1 = {(m, n): T[m][n] / (m * (m - 1)) for m in range(2, DEG + 1) for n in range(DEG + 1)}

# ---------------- A2: PDE recurrence  2U_mn - U_{m-1,n} - U_{m,n-1} + U_{m-1,n-1} = [m=0]([n=0]-2[n=1]+[n=2])
U = {}
def Ug(m, n):
    return U.get((m, n), Fr(0)) if m >= 0 and n >= 0 else Fr(0)
for m in range(DEG):
    for n in range(DEG + 1):
        src = Fr({0: 1, 1: -2, 2: 1}.get(n, 0)) if m == 0 else Fr(0)
        U[(m, n)] = (src + Ug(m - 1, n) + Ug(m, n - 1) - Ug(m - 1, n - 1)) / 2
W2 = {(m + 2, n): U[(m, n)] / ((m + 2) * (m + 1)) for m in range(DEG - 1) for n in range(DEG + 1)}

# ---------------- A3: bivariate expansion of sum_k p^k/(2^(k-1)k(k-1)), truncated to degree DEG in each variable
def pmul(A, B):
    C = {}
    for (i, j), a in A.items():
        for (k, l), b in B.items():
            if i + k <= DEG and j + l <= DEG:
                C[(i + k, j + l)] = C.get((i + k, j + l), 0) + a * b
    return C
p = {(1, 0): 1, (0, 1): 1, (1, 1): -1}
pk = {(0, 0): 1}
W3 = {}
for k in range(1, 2 * DEG + 1):
    pk = pmul(pk, p)
    if k >= 2:
        c = Fr(1, 2 ** (k - 1) * k * (k - 1))
        for key, v in pk.items():
            W3[key] = W3.get(key, 0) + c * v

ok = all(W1[(m, n)] == W2[(m, n)] == W3.get((m, n), 0) for m in range(2, DEG) for n in range(2, DEG))
print("A  W recursion == PDE recurrence == bivariate expansion, 2<=m,n<%d:" % DEG, ok)
print("   symmetric W_mn == W_nm:", all(W1[(m, n)] == W1[(n, m)] for m in range(2, DEG) for n in range(2, DEG)))
print("   W22, W23, W33 =", W1[(2, 2)], W1[(2, 3)], W1[(3, 3)])

# ---------------- B: head LDL^T
H = list(range(2, L))
A = [[(Fr(1, 2 * m * (m + 1)) if m == n else 0) + W1[(m, n)] for n in H] for m in H]
def ldl_pivots(A):
    A = [row[:] for row in A]
    piv = []
    for k in range(len(A)):
        d = A[k][k]
        piv.append(d)
        if d <= 0:
            return piv, False
        for i in range(k + 1, len(A)):
            f = A[i][k] / d
            for j in range(k, len(A)):
                A[i][j] -= f * A[k][j]
    return piv, True
piv, pd = ldl_pivots(A)
print("B  head (1/2)D+W, 2<=m,n<40: all %d LDL^T pivots > 0:" % len(piv), pd,
      "; min pivot*m(m+1) =", float(min(pv * m * (m + 1) for pv, m in zip(piv, H))))

# ---------------- C: LiuHead integer matrix and closed sum
def c_(m):
    return m * (m - 1) * (m + 1) * 2 ** m
Bint = {}
for m in H:
    for n in H:
        v = c_(m) * c_(n) * ((Fr(1, 2 * m * (m + 1)) if m == n else 0) + W1[(m, n)])
        assert v.denominator == 1
        Bint[(m, n)] = v.numerator
def Nmn(m, n):
    return sum((-1) ** i * comb(m, i) * comb(n - i + m - 2, n - i) * 2 ** i for i in range(min(m, n) + 1))
def Bformula(m, n):
    return 2 * (m + 1) * (n - 1) * n * (n + 1) * Nmn(m, n) + (m * (m - 1) ** 2 * (m + 1) * 2 ** (2 * m - 1) if m == n else 0)
print("C  LiuHead.B(m,n) == c_m c_n ((1/2)D delta + W) for 2<=m,n<40:", all(Bint[(m, n)] == Bformula(m, n) for m in H for n in H))
print("   LiuHead.Nmn(m,n) == 2^(m+n-1) t^(m)_n for 2<=m,n<40:", all(Nmn(m, n) == T[m][n] * 2 ** (m + n - 1) for m in H for n in H))
P = (1 << 61) - 1
hsh = sum((i * 41 + j + 1) * Bint[(i, j)] for i in H for j in H) % P
print("   hash sum_{m,n} (41m+n+1) B(m,n) mod 2^61-1 =", hsh)
print("   sha256 of the matrix (decimal rows) =",
      hashlib.sha256("\n".join(" ".join(str(Bint[(m, n)]) for n in H) for m in H).encode()).hexdigest()[:32])

# ---------------- D: tail constants
rho, kap = Fr(49, 25), Fr(12, 17)
TT = t_table(121, 121)
worst = max(TT[m][n] ** 2 * rho ** n / kap ** (2 * (m - 1)) for m in range(1, 121) for n in range(121))
print("D  max_{m,n<=120} (t^(m)_n)^2 rho^n / kappa^(2(m-1)) = %.6f  (Lean bound 15926/225 = %.4f)" % (float(worst), 15926 / 225))
print("   (2(1-b)(2-b))-norm check: 4+9rho+rho^2 = %s, /(2-r)^2 = %s" % (4 + 9 * rho + rho ** 2, (4 + 9 * rho + rho ** 2) / Fr(9, 25)))
r_inv = Fr(5, 7)
Wb = lambda m, n: Fr(9, 2) * kap ** (m - 1) * r_inv ** n
# geometric majorants used in Lean: sum_n r_inv^n <= 7/2, sum_{m>=2} kap^(m-1) <= kap/(1-kap) = 12/5
gT = Fr(9, 4) * Fr(7, 2)            # (1/2) sum_n Wb(k,n) / kap^(k-1)
gH = Fr(9, 4) * Fr(12, 5)           # (1/2) sum_m Wb(m,k) / r_inv^k
condT = all((gT * kap ** (k - 1) + gH * r_inv ** k) * k * (k + 1) <= 1 for k in range(40, 400))
condH = all((gT * r_inv ** 40 + Fr(9, 4) * kap ** 39 / (1 - kap)) * 2 * k * (k + 1) <= 1 for k in range(2, 40))
print("   R_k <= D_k for 40<=k<400:", condT, "; R_k <= D_k/2 for 2<=k<40:", condH)
print("   worst k>=40 value R_40 * 40*41 = %.4g" % float((gT * kap ** 39 + gH * r_inv ** 40) * 1640))
print("   |W_mn| <= (9/2) kappa^(m-1) (5/7)^n for m,n<=120:",
      all(abs(TT[m][n]) / (m * (m - 1)) <= Wb(m, n) for m in range(2, 121) for n in range(121)))

# ---------------- E: Liu's O and the identity
# integrand of (78): xy(1+w) log((1+w)/2) + (1-I) log(1-I),  w = (1-x)(1-y), I = xy(1+w).
# log((1+w)/2) = log(1 - p/2),  p = x+y-xy;  (1-I)log(1-I) = -I + sum_{k>=2} I^k/(k(k-1)).
E = 30
def mul(A, B):
    C = {}
    for (i, j), a in A.items():
        for (k, l), b in B.items():
            if i + k <= E and j + l <= E:
                C[(i + k, j + l)] = C.get((i + k, j + l), 0) + a * b
    return C
def add(A, B, s=1):
    C = dict(A)
    for key, v in B.items():
        C[key] = C.get(key, 0) + s * v
    return C
pE = {(1, 0): Fr(1), (0, 1): Fr(1), (1, 1): Fr(-1)}
logpart, pk = {}, {(0, 0): Fr(1)}
for k in range(1, 2 * E + 1):
    pk = mul(pk, pE)
    logpart = add(logpart, {kk: -v / (k * 2 ** k) for kk, v in pk.items()})
w = {(0, 0): Fr(1), (1, 0): Fr(-1), (0, 1): Fr(-1), (1, 1): Fr(1)}
I = mul({(1, 1): Fr(1)}, add({(0, 0): Fr(1)}, w))
term1 = mul(I, logpart)
Gpart, Ik = {}, {(0, 0): Fr(1)}
for k in range(1, E + 1):
    Ik = mul(Ik, I)
    if k >= 2:
        Gpart = add(Gpart, {kk: v / (k * (k - 1)) for kk, v in Ik.items()})
O = add(add(term1, I, -1), Gpart)
def gram(m, n):
    s = Fr(0)
    for k in range(2, E + 1):
        for i in range(1, k + 1):
            gm = comb(i, m - k) * (-1) ** (m - k) if 0 <= m - k <= i else 0
            gn = comb(i, n - k) * (-1) ** (n - k) if 0 <= n - k <= i else 0
            s += Fr(comb(k, i), k * (k - 1)) * gm * gn
    return s
okE = all(O.get((m, n), 0) == W1[(m - 1, n - 1)] + (Fr(1, m * (m - 1)) if m == n else 0) + gram(m, n)
          for m in range(3, E + 1) for n in range(3, E + 1))
print("E  O_mn == W_{m-1,n-1} + delta/(m(m-1)) + Gram_mn for 3<=m,n<=%d:" % E, okE,
      "; O33,O34,O44,O22 =", O[(3, 3)], O[(3, 4)], O[(4, 4)], O[(2, 2)])
OL = [[O.get((m, n), 0) for n in range(3, E + 1)] for m in range(3, E + 1)]
print("   Liu's section [O]_{3<=m,n<=%d} positive definite (exact LDL^T):" % E, ldl_pivots(OL)[1])

# ---------------- F: Liu's formula (80) for [x^m y^n] log(1-I)
def liu80(m, n):
    s = Fr(0)
    for k in range(-(-max(m, n) // 2), min(m, n) + 1):
        if k == 0:
            continue
        for d in range(max(m + n - 3 * k, 0), min(m, n) - k + 1):
            a = d + 3 * k - m - n
            s += Fr(1, k) * (comb(k, a) if 0 <= a <= k else 0) * comb(m + n - d - 2 * k, m - k - d) * comb(n - k, d)
    return (-1) ** (m + n + 1) * s
logI, Ik = {}, {(0, 0): Fr(1)}
for k in range(1, E + 1):
    Ik = mul(Ik, I)
    logI = add(logI, {kk: -v / k for kk, v in Ik.items()})
J = mul({(1, 1): Fr(1)}, w)       # xy(1-x)(1-y)
logJ, Jk = {}, {(0, 0): Fr(1)}
for k in range(1, E + 1):
    Jk = mul(Jk, J)
    logJ = add(logJ, {kk: -v / k for kk, v in Jk.items()})
rng = [(m, n) for m in range(1, 16) for n in range(1, 16)]
print("F  Liu (80) == [x^m y^n] log(1-I) for 1<=m,n<16:", all(liu80(m, n) == logI.get(k, 0) for (m, n), k in zip(rng, rng)),
      "; at (1,1): (80) gives", liu80(1, 1), ", true", logI[(1, 1)])
print("   Liu (80) == [x^m y^n] log(1 - xy(1-x)(1-y)) for 1<=m,n<16:",
      all(liu80(m, n) == logJ.get((m, n), 0) for (m, n) in rng))
