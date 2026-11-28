"""Cross-check exact_hw.min_upset_sum against brute-force enumeration of all up-sets (n <= 4, random rational w).
Also a negative control: a deliberately bad w must be rejected. Usage: test_mincut.py FAM4_BIN"""
import sys, random, itertools, numpy as np
from fractions import Fraction
from exact_hw import members, covers, min_upset_sum
random.seed(7)
fams = np.fromfile(sys.argv[1], dtype=np.uint64); n = 4; checked = 0
for f in fams:
    F = members(int(f), n)
    if len(F) < 2: continue
    ups = set()
    for r in range(len(F) + 1):
        for V in itertools.combinations(F, r):
            Vs = set(V)
            if all(b in Vs for a in V for b in F if (a & b) == a): ups.add(frozenset(V))
    for _ in range(3):
        c = {a: Fraction(random.randint(-9, 9), random.randint(1, 5)) for a in F}
        brute = min(sum(c[a] for a in V) for V in ups)  # includes empty up-set (value 0)
        assert brute == min_upset_sum(F, covers(F), c), (F, c)
        checked += 1
print("min-cut == brute force on", checked, "random instances over", len(fams), "families")
# negative control: F = {∅,{0},{1},{0,1}} with w = point mass on an element outside the ground set
F = [0, 1, 2, 3]; c = {a: 2 * Fraction(0) - 1 for a in F}
assert min_upset_sum(F, covers(F), c) < 0; print("negative control rejected")
