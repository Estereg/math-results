# Exploratory high-precision check of Liu's PSD hypothesis (NOT a proof).
# Q(mu) = -sum_{i,j} c_i c_j h(I(x_i,x_j)),  I = xy + x(1-x)y(1-y),  constraints sum c = sum c x = sum c x^2 = 0.
import sys, mpmath as mp
mp.mp.dps = int(sys.argv[2]) if len(sys.argv) > 2 else 150
N = int(sys.argv[1])
def h(t):
    if t <= 0 or t >= 1: return mp.mpf(0)
    return -t*mp.log(t) - (1-t)*mp.log(1-t)
def I(x, y): return x*y + x*(1-x)*y*(1-y)
mode = sys.argv[3] if len(sys.argv) > 3 else "cheb"
if mode == "cheb":
    xs = [(1 - mp.cos(mp.pi*(2*i+1)/(2*N)))/2 for i in range(N)]
elif mode == "unif":
    xs = [mp.mpf(i)/(N-1) for i in range(N)]
else:
    lo, hi = map(mp.mpf, mode.split(","))
    xs = [lo + (hi-lo)*(1 - mp.cos(mp.pi*(2*i+1)/(2*N)))/2 for i in range(N)]
A = mp.matrix(N, N)
for i in range(N):
    for j in range(N):
        A[i, j] = -h(I(xs[i], xs[j]))
# basis of the constraint subspace: orthonormalise complement of span{1,x,x^2}
V = mp.matrix(N, 3)
for i in range(N):
    V[i, 0] = 1; V[i, 1] = xs[i]; V[i, 2] = xs[i]**2
Qm, R = mp.qr(V)          # full QR: first 3 columns span V
Z = Qm[:, 3:]
B = Z.T * A * Z
B = (B + B.T)/2
ev = mp.eigsy(B, eigvals_only=True)
ev = sorted([e for e in ev])
print("N", N, "dps", mp.mp.dps, "mode", mode)
print("smallest:", [mp.nstr(e, 8) for e in ev[:6]])
print("largest:", [mp.nstr(e, 8) for e in ev[-3:]])
print("negatives:", sum(1 for e in ev if e < 0))
