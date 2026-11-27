"""A401159: T(n,m) = number of binary n x m matrices with at most two 1's in each row and each column.
Proved formulas:  T(n,2) = (1+n+C(n,2))^2 = A086601(n),
                  T(n,3) = (1+n+C(n,2))^3 - n^4 + C(n,2)  ( = conjectured degree-6 polynomial ).
This script (a) checks the polynomial identity exactly, (b) brute-forces T(n,2), T(n,3) for small n,
(c) compares with the OEIS data."""
from fractions import Fraction as F
from itertools import product
from math import comb
def conj3(n): return 1 + n + F(11,4)*n**2 + F(13,8)*n**3 + F(1,8)*n**4 + F(3,8)*n**5 + F(1,8)*n**6
def mine3(n): return (1+n+comb(n,2))**3 - n**4 + comb(n,2)
# two polynomials of degree <= 6 agreeing at 7 points are identical; check 40 points
assert all(conj3(n)==mine3(n) for n in range(0,40))
def brute(n,m):
    c=0
    rows=[r for r in product((0,1),repeat=m) if sum(r)<=2]
    def rec(i,colsum):
        nonlocal c
        if i==n: c+=1; return
        for r in rows:
            cs=tuple(a+b for a,b in zip(colsum,r))
            if max(cs)<=2: rec(i+1,cs)
    rec(0,(0,)*m); return c
data=[2,4,16,7,49,265,11,121,1081,7343,16,256,3481,37441,304186,22,484,9367,149311,1859926,17525812,29,841,22009,490631,8871241,124920349,1336221251,37,1369,46585]
tri={}; i=0
for n in range(1,9):
    for m in range(1,n+1):
        if i<len(data): tri[(n,m)]=data[i]; i+=1
for n in range(1,9):
    a2=(1+n+comb(n,2))**2; a3=mine3(n)
    b2=brute(n,2); b3=brute(n,3) if n<=7 else None
    print(n,'T(n,2):',a2,b2,tri.get((n,2),tri.get((2,n))),'| T(n,3):',a3,b3,tri.get((n,3),tri.get((3,n))))
    assert a2==b2 and (b3 is None or a3==b3)
    for key,val in (((n,2),a2),((n,3),a3)):
        o=tri.get(key,tri.get(key[::-1]))
        assert o is None or o==val
print("all checks passed")
