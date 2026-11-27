# Numerical end-to-end sanity check (NOT part of the proof) of the identity
#   -sum c_i c_j h(I(x_i,x_j)) = sum_{m,n>=2} Et[m][n] M_{m+1} M_{n+1} + sum_{k>=2} sum_{i=1..k} C(k,i) B_{k,i}^2/(k(k-1))
# for signed measures mu = sum c_i delta_{x_i} with sum c = sum c x = sum c x^2 = 0.
import random, mpmath as mp
from math import comb
from verify_psd import Wt
mp.mp.dps = 60
random.seed(1)
def h(t): return mp.mpf(0) if t <= 0 or t >= 1 else -t*mp.log(t) - (1-t)*mp.log(1-t)
TR = 150
WT = {(m, n): mp.mpf(Wt(m, n).numerator)/Wt(m, n).denominator for m in range(2, TR) for n in range(2, TR)}
for trial in range(4):
    N = 6
    xs = sorted(mp.mpf(random.randint(0, 850))/1000 for _ in range(N))
    if trial == 3: xs[0] = mp.mpf(0)
    # null space of the 3 x N moment matrix: pick random combination
    A = mp.matrix(3, N)
    for i in range(N):
        A[0, i] = 1; A[1, i] = xs[i]; A[2, i] = xs[i]**2
    free = [mp.mpf(random.randint(-10, 10)) for _ in range(N-3)]
    rhs = -A[:, 3:]*mp.matrix(free)
    c3 = mp.lu_solve(A[:, :3], rhs)
    c = [c3[0], c3[1], c3[2]] + free
    lhs = -sum(c[i]*c[j]*h(xs[i]*xs[j]*(1 + (1-xs[i])*(1-xs[j]))) for i in range(N) for j in range(N))
    M = lambda k: sum(ci*x**k for ci, x in zip(c, xs))
    assert abs(M(0)) < 1e-40 and abs(M(1)) < 1e-40 and abs(M(2)) < 1e-40
    mom = [M(k) for k in range(TR+2)]
    q1 = sum(mom[m+1]**2/(m*(m+1)) for m in range(2, TR)) + sum(WT[m, n]*mom[m+1]*mom[n+1] for m in range(2, TR) for n in range(2, TR))
    q2 = mp.mpf(0)
    for k in range(2, TR):
        for i in range(1, k+1):
            Bki = sum(ci*x**k*(1-x)**i for ci, x in zip(c, xs))
            q2 += comb(k, i)*Bki**2/(k*(k-1))
    print(f"trial {trial}: lhs={mp.nstr(lhs, 15)}  Q*={mp.nstr(q1, 15)}  extra={mp.nstr(q2, 15)}  lhs-(Q*+extra)={mp.nstr(lhs-q1-q2, 5)}")
