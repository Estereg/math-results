"""Corollary (partial result on the last conjecture of A400778):
T(n,k) < 4^((n-1)(k-1)) for 3 <= n <= 6 and all k >= 3, using only the proved recurrences and exact base values.
Ratio induction: r_k = T(n,k)/T(n,k-1) stays in [L, 4^(n-1)) for k >= 3."""
from fractions import Fraction as F
base={3:[1,16,240],4:[1,64,3584],5:[1,256,53504,10747904,2138112000],6:[1,1024,798720,587202560,424279015424]}
q={3:[16,-16],4:[64,-512],5:[256,-11776,65536,-65536],6:[1024,-237568,12582912,-150994944]}
L={3:14,4:50,5:190,6:600}
for n in (3,4,5,6):
    T=base[n]; B=4**(n-1); l=L[n]; c=q[n]
    r=[F(T[i],T[i-1]) for i in range(1,len(T))]
    assert r[0]==B and all(l<=x<B for x in r[1:])            # base ratios r_2 = B, r_3.. in [l,B)
    assert T[2]<B**2
    if n<=4:
        # r_k = c0 + c1/r_{k-1}, c1<0, r_{k-1} in [l,B]  =>  r_k in [c0 + c1/l, c0) 
        assert c[0]==B and c[1]<0 and B+F(c[1],l)>=l
    else:
        # upper: c1*T(k-2)+c2*T(k-3)+c3*T(k-4) < (c1*l + c2)*T(k-3) < 0
        assert c[0]==B and c[1]<0 and c[2]>0 and c[3]<0 and c[1]*l+c[2]<0
        # lower: T(k) >= (c0 + c1/l + c3/l^3) T(k-1) >= l T(k-1)
        assert B+F(c[1],l)+F(c[3],l**3)>=l
    print(n,"ratios stay in [%d,%d): T(%d,k) < %d^(k-1) for all k>=3"%(l,B,n,B))
