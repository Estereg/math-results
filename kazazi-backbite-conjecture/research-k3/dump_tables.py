#!/usr/bin/env python3
"""Readable dumps: tables/L2_derivations.txt, tables/L3_split_derivations.txt, tables/KL_piece_chains.txt"""
import pickle, sys
from common import show, pstr
from piece_level import piece_test, fmt
from piece_refine import solve
from gen_lemmas import classes

def dump(t, out, ind=0, seen=None):
    if seen is None: seen = {}
    pad = '  ' * ind; w = t[1]
    if id(t) in seen:
        out.write(pad + '[same as #%d]\n' % seen[id(t)]); return
    seen[id(t)] = len(seen) + 1
    out.write(pad + '#%d %s\n' % (seen[id(t)], show(w)))
    if t[0] == 'leaf':
        out.write(pad + '   chain: ' + ' -> '.join(pstr(w[0], z) for z in t[2]) + '\n'); return
    _, _, Y, c, c2, ch = t
    cn = lambda x, e: e if x == e else ('v%d' % x)
    out.write(pad + "   LEMMA 1 on Y=%s with c=%s, c'=%s  (%d cases)\n" % (pstr(w[0], Y), cn(c, 'A'), cn(c2, 'B'), len(ch)))
    for d, sub in ch:
        out.write(pad + '   case ' + d + ':\n'); dump(sub, out, ind + 3, seen)

for k, fn in ((2, 'tables/L2_derivations.txt'), (3, 'tables/L3_split_derivations.txt')):
    res = pickle.load(open('out_pure_L%d.pkl' % k, 'rb'))
    with open(fn, 'w') as out:
        out.write('Pure (L%d) worlds that need Lemma 1; leaves are chains of (L%d)-steps (junction distance <= %d).\n' % (k, k - 1, k - 1))
        out.write("Notation: vN point, SN segment, -SN reversed segment; E = known adjacencies of points.\n\n")
        for r in sorted(res, key=lambda r: (r[4], r[5])):
            if r[1]:
                out.write('=' * 100 + '\nblock pattern %s shapes %s: split depth %d, %d split nodes\n' % (r[4], r[5], r[1], r[2][0]))
                dump(r[3], out)
with open('tables/KL_piece_chains.txt', 'w') as out:
    out.write('Key Lemma <= (L3): one chain per class (k; e, cw, c1, c2). Pieces K1..Kk of P, K\' = reversed.\n')
    out.write('Each arrangement is a Hamiltonian path of F (junctions are hypotheses of the configuration);\n')
    out.write('consecutive arrangements differ in <= 3 edges. Profile = (#steps of size 3, #steps of size 2, #steps).\n\n')
    for ci, cls in enumerate(classes()):
        c, ch = piece_test(cls)
        if c is not None:
            out.write('%2d %s %s : %s\n' % (ci, cls, c, ' -> '.join(fmt(z) for z in ch)))
        else:
            out.write('%2d %s : no piece-level chain; refined:\n' % (ci, cls))
            j = 2 if ci in (60, 61) else 3
            for name, ch2 in (('|K%d| = 1' % (j + 1), solve(cls, single={j})), ('|K%d| >= 2, first vertex w of K%d detached' % (j + 1, j + 1), solve(cls, detach=[(j, 'F')]))):
                out.write('      %s: %s\n' % (name, ' -> '.join(str(z) for z in ch2)))
print('written')
