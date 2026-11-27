import sys, mpmath as mp
mp.mp.dps = 300
N = int(sys.argv[1])
xs = [(1 - mp.cos(mp.pi*(2*i+1)/(2*N)))/2 for i in range(N)]
def test(name, k, cons):
    V = mp.matrix(N, len(cons))
    for i in range(N):
        for c, f in enumerate(cons): V[i, c] = f(xs[i])
    Qm, R = mp.qr(V); Z = Qm[:, len(cons):]
    A = mp.matrix(N, N)
    for i in range(N):
        for j in range(i, N):
            A[i, j] = A[j, i] = k(xs[i], xs[j])
    B = Z.T*A*Z; B = (B+B.T)/2
    ev = sorted(mp.eigsy(B, eigvals_only=True))
    print(f"{name:34s} neg={sum(1 for e in ev if e<0):2d} min={mp.nstr(ev[0],5)} max={mp.nstr(ev[-1],5)} smallest|.|: {[mp.nstr(e,3) for e in sorted(ev,key=abs)[:3]]}")
one = lambda s: mp.mpf(1); lin = lambda s: s
G2 = lambda q: (1 + (1-q)*mp.log(1-q)/q) if 0 < q < 1 else (mp.mpf(1) if q >= 1 else mp.mpf(0))
test("C*: (1+st)log(1+st)+G2(s't')", lambda s,t: (1+s*t)*mp.log(1+s*t) + G2((1-s)*(1-t)), [one, lin])
for th in ["0.05", "0.3", "0.6", "0.9", "0.99", "1"]:
    th_ = mp.mpf(th)
    test(f"L_theta, theta={th}", lambda s,t: (s*t)**2/(1+th_*s*t) + (1-s)*(1-t)/(1-th_*(1-s)*(1-t)) if not (th_==1 and s==0 and t==0) else mp.mpf(0), [one, lin])
