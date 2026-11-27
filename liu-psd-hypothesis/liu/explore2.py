import sys, mpmath as mp
mp.mp.dps = 300
N = int(sys.argv[1])
xs = [(1 - mp.cos(mp.pi*(2*i+1)/(2*N)))/2 for i in range(N)]
G = lambda t: (1-t)*mp.log(1-t) + t if t < 1 else mp.mpf(1)
phi = lambda w: (1+w)*mp.log(1+w) - w
kern = {
 "full  -h(I)": lambda x,y: (lambda I: I*mp.log(I) + (1-I)*mp.log(1-I) if 0<I<1 else mp.mpf(0))(x*y*(1+(1-x)*(1-y))),
 "K1 = xy*phi(w)": lambda x,y: x*y*phi((1-x)*(1-y)),
 "K1 + I^2/2": lambda x,y: x*y*phi((1-x)*(1-y)) + (x*y*(1+(1-x)*(1-y)))**2/2,
 "K1 + I^2/2 + I^3/6": lambda x,y: x*y*phi((1-x)*(1-y)) + (x*y*(1+(1-x)*(1-y)))**2/2+ (x*y*(1+(1-x)*(1-y)))**3/6,
 "K1 + G(xy)": lambda x,y: x*y*phi((1-x)*(1-y)) + G(x*y),
 "phi(w) alone": lambda x,y: phi((1-x)*(1-y)),
 "(1+w)log(1+w)": lambda x,y: (1+(1-x)*(1-y))*mp.log(1+(1-x)*(1-y)),
}
V = mp.matrix(N, 3)
for i in range(N):
    V[i, 0] = 1; V[i, 1] = xs[i]; V[i, 2] = xs[i]**2
Qm, R = mp.qr(V); Z = Qm[:, 3:]
for name, k in kern.items():
    A = mp.matrix(N, N)
    for i in range(N):
        for j in range(i, N):
            A[i, j] = A[j, i] = k(xs[i], xs[j])
    B = Z.T*A*Z; B = (B+B.T)/2
    ev = sorted(mp.eigsy(B, eigvals_only=True))
    print(f"{name:22s} neg={sum(1 for e in ev if e<0):2d} min={mp.nstr(ev[0],5)} max={mp.nstr(ev[-1],5)}  5 smallest |.|: {[mp.nstr(e,3) for e in sorted(ev,key=abs)[:4]]}")
