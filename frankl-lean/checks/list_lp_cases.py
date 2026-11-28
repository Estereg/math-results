"""Print the families of FILE (n points) that need an LP certificate (no local/minimal-member certificate),
with the exact certificate w found. Usage: list_lp_cases.py FILE n PART NPARTS"""
import sys, numpy as np
from exact_hw import members, certify
fn, n, part, nparts = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
for i, f in enumerate(np.fromfile(fn, dtype=np.uint64)):
    if i % nparts != part: continue
    F = members(int(f), n)
    if len(F) < 2: continue
    kind, w = certify(F, n)
    if kind not in ("local", "minimal"):
        print(kind, len(F), [format(a, '06b')[::-1] for a in F], [str(x) for x in w], flush=True)
