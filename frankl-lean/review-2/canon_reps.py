"""Write one representative (numerically smallest relabelling) per S_n-orbit. Usage: canon_reps.py IN n OUT"""
import sys, itertools, numpy as np
fn, n, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
fams = np.fromfile(fn, dtype=np.uint64)
ptab = [[sum(1 << p[b] for b in range(n) if (m >> b) & 1) for m in range(1 << n)] for p in itertools.permutations(range(n))]
reps = []
for f in fams:
    f = int(f); mem = [m for m in range(1 << n) if (f >> m) & 1]
    if all(sum(1 << t[m] for m in mem) >= f for t in ptab):
        reps.append(f)
np.array(reps, dtype=np.uint64).tofile(out)
print(fn, "families", len(fams), "orbit reps", len(reps))
