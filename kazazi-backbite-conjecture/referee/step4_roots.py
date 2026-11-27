"""STEP 4, part 2: (i) run the referee's checker on every certificate node,
(ii) check that every one of the referee's OWN 3304 worlds (worlds.py, built
independently from REPORT section 5) is subsumed by a root of the certificate
file of its class, i.e. every model of the referee's world is a model of a
certified root world (same item structure and X', root's E contained in the
adjacencies the referee's world knows, root's NE contained in {uv})."""
import os, sys
import worlds as W
import checker as C

stats = dict(goal=0, go=0, cases=0, contradictory=0, moves=0, unused_children=0)
roots = {}
for fn in sorted(os.listdir('certs_json')):
    if fn.endswith('.json'):
        cls, rs = C.check_file(os.path.join('certs_json', fn), stats)
        assert cls not in roots
        roots[cls] = rs
print('all certificate nodes accepted:', stats)
print('certificate files:', len(roots), 'roots:', sum(len(r) for r in roots.values()))
assert set(roots) == set(W.my_classes()), 'class lists differ'
print('the 84 classes of the certificates are exactly the referee\'s 84 classes')

mine = W.all_worlds()
exact = sub = 0
used_roots = set()
for w in mine:
    kinds = ['v' if x == 'P' else 's' for x in w['items']]
    E = [tuple(p) for p in (w['E'] | w['EP'])]
    N = [tuple(p) for p in w['N']]
    m = C.World(kinds, w['Xp'], E, N)
    assert not m.contradictory()
    hit = None
    for st, r in roots[w['cls']].items():
        if C.subsumes(r, m):
            hit = (st, r); break
    if hit is None:
        print('NOT COVERED:', w['cls'], w['shape'], ''.join(kinds), w['Xp'], sorted(m.K), sorted(m.NE)); sys.exit(1)
    used_roots.add((w['cls'], hit[0]))
    if hit[1].K == m.K and hit[1].NE == m.NE: exact += 1
    else: sub += 1
print('referee worlds: %d ; covered by a certified root: %d (identical hypotheses: %d, root has fewer hypotheses: %d)' % (len(mine), exact + sub, exact, sub))
print('certificate roots used: %d of %d' % (len(used_roots), sum(len(r) for r in roots.values())))
print('STEP 4 RESULT: every referee world is certified')
