#!/usr/bin/env python3
"""Negative controls for thmA_check.py: corrupt each chain of the table in one way and confirm the checker rejects it."""
import sys, collections, copy, random
sys.path.insert(0, '.')
import thmA_check as T
plain, refined = T.parse_table(T.TABLE)
def run(pl, rf, nmax=12):
    s = collections.Counter(); s['maxsteps'] = 0
    for n in range(3, nmax + 1):
        for m in range(1, n):
            for j in range(2, n + 1):
                for c1 in range(n + 1):
                    for c2 in range(n + 1):
                        try: T.check_one(n, m, j, c1, c2, pl, rf, s)
                        except AssertionError: s['FAIL'] += 1
    return s['FAIL']
import io, contextlib
rng = random.Random(0); caught = 0; tried = 0
for cls in list(plain)[:84]:
    ci, prof, arrs = plain[cls]
    # mutation: flip the orientation of one non-first piece in one interior or final arrangement
    pl = dict(plain); a2 = copy.deepcopy(arrs)
    z = a2[-1] if len(a2) == 2 else a2[rng.randrange(1, len(a2))]
    t = rng.randrange(len(z)); z[t] = (z[t][0], not z[t][1])
    if z == arrs[a2.index(z)] : continue
    pl[cls] = (ci, prof, a2); tried += 1
    with contextlib.redirect_stdout(io.StringIO()):
        f = run(pl, refined, 11)
    caught += f > 0
print('plain-chain mutations rejected: %d / %d' % (caught, tried))
# drop the middle arrangement of every chain with >= 3 arrangements (steps then may exceed 3)
c2 = 0; t2 = 0
for cls, (ci, prof, arrs) in plain.items():
    if len(arrs) < 3: continue
    pl = dict(plain); pl[cls] = (ci, prof, [arrs[0], arrs[-1]]); t2 += 1
    with contextlib.redirect_stdout(io.StringIO()):
        c2 += run(pl, refined, 11) > 0
print('shortcut mutations (drop middle arrangements) rejected: %d / %d' % (c2, t2))
