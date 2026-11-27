"""Referee: numeric check of the product formula in Shtabtsovsky's preprint (Zenodo 10.5281/zenodo.24546586)
against the referee's own DP values and the OEIS b-file."""
from mpmath import mp, mpf, cos, pi, nint
from mirror_ref import rows_T
from mirror_cert import bfile
mp.dps = 400
def formula(n, k):
    p = mpf(4) ** ((n - 1) * (k - 1))
    l = 1
    while 2 * l < n:
        m = 1
        while 2 * m < k:
            p *= 1 - cos(l * pi / n) ** 2 * cos(m * pi / k) ** 2
            m += 1
        l += 1
    return p
bad = 0; cnt = 0
for n in range(1, 8):
    T, _ = rows_T(n, 30)
    for k in range(1, 31):
        f = formula(n, k); cnt += 1
        if abs(f - T[k - 1]) > mpf(10) ** (-200) * max(1, T[k - 1]): bad += 1; print('MISMATCH', n, k, T[k - 1], f)
print('formula vs referee DP, n<=7, k<=30:', cnt, 'values, mismatches', bad)
bf = bfile('dl/b400778.txt'); bad = 0
for (n, k), v in bf.items():
    if int(nint(formula(n, k))) != v: bad += 1
print('formula vs b-file:', len(bf), 'entries, mismatches', bad)
