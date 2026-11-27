#!/usr/bin/env python3
"""Prints a stored certificate in readable form.  usage: show_cert.py CLASSINDEX [STATE like FSL.FS.X] (default: list the variants)"""
import sys, pickle, gzip
from prover import show
def nm(kinds, i): return ('v%d' if kinds[i] == 'v' else 'S%d') % i
def pstr(kinds, p): return '(' + ' '.join(('-' if d < 0 else '') + nm(kinds, i) for i, d in p) + ')'
def dump(t, ind=0, seen=None, out=sys.stdout):
    if seen is None: seen = {}
    pad = '  ' * ind; w = t[1]; kinds = w[0]
    if id(t) in seen:
        out.write(pad + '[same as node #%d]\n' % seen[id(t)]); return
    seen[id(t)] = len(seen) + 1
    out.write(pad + '#%d %s\n' % (seen[id(t)], show(w)))
    if t[0] == 'goal':
        out.write(pad + '   X  = ' + ' -> '.join(pstr(kinds, q) for q in t[2]) + '\n')
        out.write(pad + "   X' = " + ' -> '.join(pstr(kinds, q) for q in t[3]) + '\n')
        return
    _, _, Y, c, c2, ch = t
    out.write(pad + "   (GO) on Y=%s with c=%s, c'=%s\n" % (pstr(kinds, Y), c if c == 'A' else nm(kinds, c), c2 if c2 == 'B' else nm(kinds, c2)))
    for d, sub in ch:
        out.write(pad + '   case ' + d + ':\n'); dump(sub, ind + 3, seen, out)
if __name__ == '__main__':
    ci = int(sys.argv[1])
    cls, store = pickle.load(gzip.open('certs/class_%02d.pkl.gz' % ci, 'rb'))
    print('class', ci, '(k, e, cw, c1, c2) =', cls)
    if len(sys.argv) < 3:
        for st, t in store.items(): print('  ', '.'.join(st), ' root:', show(t[1]))
    else:
        st = tuple(sys.argv[2].split('.')); dump(store[st])
