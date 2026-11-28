"""Translate the author's certificates (referee JSON, produced by referee/convert_certs.py with a
restricted unpickler) into Lean `Kazazi.Calc.Cert` terms for the Lean checker.

UNTRUSTED: this script only produces hints. Everything it emits is re-checked by the kernel
(`Kazazi.Calc.check`, proved sound in Kazazi/Calc/Check.lean). It mirrors the Lean definitions
exactly so that the hints are accepted.

usage: python3 -I translate.py CERTS_JSON_DIR OUT_DIR [class indices...]
       python3 -I translate.py --classes CERTS_JSON_DIR OUT_DIR          (Kazazi/KLCerts, Dirac)
       python3 -I translate.py --classes --ore CERTS_JSON_ORE_DIR OUT_DIR (Kazazi/KLCertsOre, Ore)

With --ore a split node is translated for the Ore split rule of Kazazi/Ore/Calc.lean
(`oreChildren`: the child "c ~ c'" followed by the Lemma-1 children of the world with c !~ c'),
and the output uses `ValidOre`, `checkOre_sound`, `checkNOre_valid`.
"""
import json, os, sys

sys.setrecursionlimit(100000)

ORE = '--ore' in sys.argv
if ORE:
    sys.argv.remove('--ore')
# names used in the generated Lean files
CALC = 'Kazazi.Ore.Calc' if ORE else 'Kazazi.Calc.Check'
CERTNS = 'KLCertsOre' if ORE else 'KLCerts'
VALID = 'ValidOre' if ORE else 'Valid'
CHECK_SOUND = 'checkOre_sound' if ORE else 'check_sound'
CHECKN_VALID = 'checkNOre_valid' if ORE else 'checkN_valid'
CLASSES = 'ClassesOre' if ORE else 'Classes'
CL = 'classListOre' if ORE else 'classList'


# ----------------------------------------------------------------- mirror of the Lean calculus
class W:
    __slots__ = ('kinds', 'xp', 'E', 'NE', '_K')

    def __init__(self, kinds, xp, E, NE):
        self.kinds = tuple(kinds)
        self.xp = tuple(xp)
        self.E = tuple(E)
        self.NE = tuple(NE)
        self._K = None

    def isSeg(self, i):
        return self.kinds[i] if 0 <= i < len(self.kinds) else False

    def size(self):
        return len(self.kinds)

    def normA(self, a):
        return (a[0], self.isSeg(a[0]) and a[1])

    def firstAtom(self, p):
        return self.normA((p[0], p[1]))

    def lastAtom(self, p):
        return self.normA((p[0], not p[1]))

    def xArr(self):
        return tuple((i, False) for i in range(self.size()))

    def consec(self, s):
        return [(self.lastAtom(s[t]), self.firstAtom(s[t + 1])) for t in range(len(s) - 1)]

    def known(self):
        if self._K is None:
            self._K = list(self.E) + self.consec(self.xArr()) + self.consec(self.xp)
        return self._K

    def revArr(self, s):
        return tuple(reversed([(i, (not d) if self.isSeg(i) else d) for (i, d) in s]))

    def addE(self, ps):
        return W(self.kinds, self.xp, self.E + tuple(ps), self.NE)

    def addNE(self, ps):
        return W(self.kinds, self.xp, self.E, self.NE + tuple(ps))


def pairIn(a, b, K):
    return any((p[0] == a and p[1] == b) or (p[0] == b and p[1] == a) for p in K)


def contra(w):
    K = w.known()
    return any(pairIn(p[0], p[1], K) for p in w.NE) or any(p[0] == p[1] for p in K)


def applyMv(w, K, mv, s):
    kind, f, k = mv
    s1 = w.revArr(s) if f else tuple(s)
    if kind == 'bb':
        if len(s1) == 0 or not (k < len(s1)):
            return None
        if 2 <= k and pairIn(w.firstAtom(s1[0]), w.firstAtom(s1[k]), K):
            return w.revArr(s1[:k]) + s1[k:]
        return None
    else:
        if len(s1) == 0:
            return None
        if 1 <= k < len(s1) and pairIn(w.firstAtom(s1[0]), w.lastAtom(s1[-1]), K):
            return s1[k:] + s1[:k]
        return None


def shiftIdx(i, k, j):
    return j if j < i else j + k - 1


def partsFwd(j, bs):
    return [(j + t, False) for t in range(len(bs))]


def partsBwd(j, bs):
    return list(reversed([(j + t, bs[t]) for t in range(len(bs))]))


def expandItem(i, parts, p):
    if p[0] == i:
        return partsBwd(i, parts) if p[1] else partsFwd(i, parts)
    return [(shiftIdx(i, len(parts), p[0]), p[1])]


def expandArr(i, parts, s):
    out = []
    for p in s:
        out.extend(expandItem(i, parts, p))
    return tuple(out)


def shiftAtom(i, parts, a):
    if a[0] == i:
        return (i + len(parts) - 1, True) if a[1] else (i, False)
    return (shiftIdx(i, len(parts), a[0]), a[1])


def normK(ks, a):
    return (a[0], (ks[a[0]] if 0 <= a[0] < len(ks) else False) and a[1])


def replace(w, i, parts):
    ks = tuple(w.kinds[:i]) + tuple(parts) + tuple(w.kinds[i + 1:])
    sa = lambda a: normK(ks, shiftAtom(i, parts, a))
    return W(ks, expandArr(i, parts, w.xp),
             [(sa(p[0]), sa(p[1])) for p in w.E], [(sa(p[0]), sa(p[1])) for p in w.NE])


def mapAtom(w, i, parts, a):
    ks = tuple(w.kinds[:i]) + tuple(parts) + tuple(w.kinds[i + 1:])
    return normK(ks, shiftAtom(i, parts, a))


def nameChildren(w, i, last):
    return [replace(w, i, [False]), replace(w, i, [True, False] if last else [False, True])]


def gammaJ(w, c, c2, f, l, p, q):
    return w.addE([(c2, w.lastAtom(p)), (c, w.firstAtom(q))]).addNE(
        [(c, w.firstAtom(f)), (c2, w.lastAtom(l))])


def insideChild(w, Y, c, c2, p):
    i = p[0]
    w2 = replace(w, i, [True, True])
    sa = lambda a: normK(w2.kinds, shiftAtom(i, [True, True], a))
    p1 = (i + 1, True) if p[1] else (i, False)
    p2 = (i, True) if p[1] else (i + 1, False)
    Y2 = expandArr(i, [True, True], Y)
    f, l = Y2[0], Y2[-1]
    return w2.addE([(sa(c2), w2.lastAtom(p1)), (sa(c), w2.firstAtom(p2))]).addNE(
        [(sa(c), w2.firstAtom(f)), (sa(c2), w2.lastAtom(l))]), sa(c), sa(c2)


def l1Children(w, Y, c, c2):
    """returns list of (child, c_in_child, c2_in_child)"""
    f, l = Y[0], Y[-1]
    out = [(w.addE([(c, w.firstAtom(f))]), c, c2), (w.addE([(c2, w.lastAtom(l))]), c, c2)]
    for t in range(len(Y) - 1):
        out.append((gammaJ(w, c, c2, f, l, Y[t], Y[t + 1]), c, c2))
    for p in Y:
        if w.isSeg(p[0]):
            out.append(insideChild(w, Y, c, c2, p))
    return out


def oreChildren(w, Y, c, c2):
    """mirror of Kazazi.Calc.oreChildren"""
    return [(w.addE([(c, c2)]), c, c2)] + l1Children(w.addNE([(c, c2)]), Y, c, c2)


def splitChildren(w, Y, c, c2):
    if ORE:
        if not (c[0] != c2[0] and c[0] < w.size() and c2[0] < w.size()):
            raise Fail('Ore split needs atoms of two different items: %r %r' % (c, c2))
        return oreChildren(w, Y, c, c2)
    return l1Children(w, Y, c, c2)


# ----------------------------------------------------------------- the author's worlds
def author_world(d):
    kinds = [k == 's' for k in d['kinds']]
    xp = tuple((i, (dd == -1) if kinds[i] else False) for i, dd in d['Xp'])
    E = [((a, False), (b, False)) for a, b in d['E']]
    NE = [((a, False), (b, False)) for a, b in d['NE']]
    return W(kinds, xp, E, NE)


def author_arr(w, seq):
    return tuple((i, (dd == -1) if w.isSeg(i) else False) for i, dd in seq)


def subsumes(wa, wm):
    """every model of wm is a model of wa (author's child), structure identical up to X' reversal"""
    if wa.kinds != wm.kinds:
        return False
    if not (wa.xp == wm.xp or wa.xp == wm.revArr(wm.xp)):
        return False
    Km = wm.known()
    for a, b in wa.E:
        if not pairIn(a, b, Km):
            return False
    for a, b in wa.NE:
        if not pairIn(a, b, wm.NE):
            return False
    return True


class Fail(Exception):
    pass


STATS = dict(leaf=0, split=0, name=0, dummy=0, moves=0)


def find_moves(wm, chain_author, start):
    """moves for wm taking `start` along the author's chain (arrangements up to reversal)."""
    K = wm.known()
    cur = tuple(start)
    mvs = []
    for t in chain_author[1:]:
        t = author_arr(wm, t)
        trev = wm.revArr(t)
        if cur == t or cur == trev:
            continue
        found = None
        for kind in ('bb', 'rot'):
            for f in (False, True):
                for k in range(1, len(cur)):
                    r = applyMv(wm, K, (kind, f, k), cur)
                    if r is not None and (r == t or r == trev):
                        found = ((kind, f, k), r)
                        break
                if found:
                    break
            if found:
                break
        if not found:
            raise Fail('no move %r -> %r' % (cur, t))
        mvs.append(found[0])
        cur = found[1]
    return mvs, cur


def translate(wm, node, nodes, worlds):
    if node['t'] == 'goal':
        m1, r1 = find_moves(wm, node['cx'], wm.xArr())
        m2, r2 = find_moves(wm, node['cxp'], wm.xp)
        if not (r1 == r2 or r1 == wm.revArr(r2)):
            raise Fail('chains do not meet')
        STATS['leaf'] += 1
        STATS['moves'] += len(m1) + len(m2)
        return ('leaf', m1, m2)
    # split
    Y = author_arr(wm, node['Y'])
    c = wm.firstAtom(Y[0]) if node['c'] == 'A' else (node['c'], False)
    c2 = wm.lastAtom(Y[-1]) if node['c2'] == 'B' else (node['c2'], False)
    achildren = [(worlds[j], nodes[j]) for _, j in node['ch']]
    subs = []
    for (cm, cc, cc2) in splitChildren(wm, Y, c, c2):
        if contra(cm):
            STATS['dummy'] += 1
            subs.append(('leaf', [], []))
            continue
        newE = list(cm.E[len(wm.E):])
        atoms = [cc, cc2] + [a for pr in newE for a in pr]
        subs.append(resolve(cm, atoms, achildren, nodes, worlds))
    STATS['split'] += 1
    return ('split', Y, c, c2, subs)


def resolve(cm, atoms, achildren, nodes, worlds):
    for a in atoms:
        if cm.isSeg(a[0]):
            i, last = a[0], a[1]
            subs = []
            for parts, ch in zip(([False], [True, False] if last else [False, True]),
                                 nameChildren(cm, i, last)):
                if contra(ch):
                    STATS['dummy'] += 1
                    subs.append(('leaf', [], []))
                    continue
                atoms2 = [mapAtom(cm, i, parts, b) for b in atoms]
                subs.append(resolve(ch, atoms2, achildren, nodes, worlds))
            STATS['name'] += 1
            return ('name', i, last, subs)
    for wa, na in achildren:
        if subsumes(wa, cm):
            return translate(cm, na, nodes, worlds)
    raise Fail('no author child matches kinds=%s xp=%s E=%s NE=%s' % (cm.kinds, cm.xp, cm.E, cm.NE))


# ----------------------------------------------------------------- Lean output
def lb(b):
    return 'true' if b else 'false'


def l_item(p):
    return '(%d,%s)' % (p[0], lb(p[1]))


def l_atom(a):
    return '(%d,%s)' % (a[0], lb(a[1]))


def l_world(w):
    return '{ kinds := [%s], xp := [%s], E := [%s], NE := [%s] }' % (
        ','.join(lb(k) for k in w.kinds), ','.join(l_item(p) for p in w.xp),
        ','.join('(%s,%s)' % (l_atom(a), l_atom(b)) for a, b in w.E),
        ','.join('(%s,%s)' % (l_atom(a), l_atom(b)) for a, b in w.NE))


def l_mv(m):
    return '.%s %s %d' % (m[0], lb(m[1]), m[2])


def l_certs(subs):
    out = '.nil'
    for s in reversed(subs):
        out = '(.cons %s %s)' % (l_cert(s), out)
    return out


def l_cert(c):
    if c[0] == 'hyp':
        return '.hyp'
    if c[0] == 'leaf':
        return '(.leaf [%s] [%s])' % (','.join(l_mv(m) for m in c[1]), ','.join(l_mv(m) for m in c[2]))
    if c[0] == 'split':
        return '(.split [%s] %s %s %s)' % (','.join(l_item(p) for p in c[1]), l_atom(c[2]),
                                          l_atom(c[3]), l_certs(c[4]))
    return '(.name %d %s %s)' % (c[1], lb(c[2]), l_certs(c[3]))


def main():
    src, outdir = sys.argv[1], sys.argv[2]
    which = [int(x) for x in sys.argv[3:]]
    files = sorted(f for f in os.listdir(src) if f.endswith('.json'))
    for fn in files:
        idx = int(fn[6:8])
        if which and idx not in which:
            continue
        data = json.load(open(os.path.join(src, fn)))
        nodes = data['nodes']
        worlds = [author_world(nd['w']) for nd in nodes]
        lines = []
        for k, (st, r) in enumerate(data['variants']):
            wroot = worlds[r]
            cert = translate(wroot, nodes[r], nodes, worlds)
            lines.append((st, k, wroot, cert))
        name = 'C%02d' % idx
        with open(os.path.join(outdir, name + '.lean'), 'w') as fo:
            fo.write('import Kazazi.Calc.Check\n\n')
            fo.write('/-! Generated by Kazazi/tools/translate.py from certificate file %s,\n'
                     '    class %s. Each root world is checked by kernel evaluation. -/\n\n' % (fn, data['cls']))
            fo.write('namespace Kazazi.Certs.%s\nopen Kazazi.Calc\n\n' % name)
            for st, k, w, cert in lines:
                fo.write('/-- class %s, shape %s -/\ndef w%d : World := %s\n\n' % (data['cls'], st, k, l_world(w)))
                fo.write('def c%d : Cert := %s\n\n' % (k, l_cert(cert)))
                fo.write('theorem valid%d : Valid w%d := check_sound c%d w%d (by decide +kernel)\n\n' % (k, k, k, k))
            fo.write('end Kazazi.Certs.%s\n' % name)
        print(fn, data['cls'], 'roots', len(lines), STATS, flush=True)


if __name__ == '__main__' and sys.argv[1] != '--classes':
    main()


# ----------------------------------------------------------------- class worlds (Kazazi/KL/ClassWorld.lean)
def zP(k):
    return [(t, False) for t in range(k)]


def flipAll(s):
    return list(reversed([(i, not d) for (i, d) in s]))


def zPp(k, w):
    z = zP(k)
    return flipAll(z[:w]) + z[w:]


def exitWord(Z, c, mu):
    if c < mu:
        return Z[:c] + flipAll(Z[c:mu]) + Z[mu:]
    return Z[:mu] + flipAll(Z[mu:c]) + Z[c:]


def fstA(p):
    return (p[0], p[1])


def lstA(p):
    return (p[0], not p[1])


def getq(Z, i):
    return Z[i] if 0 <= i < len(Z) else None


def exitFacts(Z, c, mu, x, y):
    out = []
    if c < mu:
        p = getq(Z, c)
        if p is not None:
            out.append((y, fstA(p)))
        if c != 0:
            p = getq(Z, max(c - 1, 0))
            if p is not None:
                out.append((x, lstA(p)))
    else:
        p = getq(Z, max(c - 1, 0))
        if p is not None:
            out.append((x, lstA(p)))
        p = getq(Z, c)
        if p is not None:
            out.append((y, fstA(p)))
    return out


def cd_wf(k, e, w, c1, c2):
    ep = w - e if e < w else e
    c2s = w - c2 if c2 <= w else c2
    return (1 <= e < k and 1 <= w < k and e != w and c1 <= k and c1 != e and c2 <= k and c2 != ep
            and all(t in (0, k, e, w, c1, c2s) for t in range(k + 1)))


def gworld(k, e, w, c1, c2):
    ep = w - e if e < w else e
    uA, vA = (e - 1, True), (e, False)
    xA, yA = (vA, uA) if e < w else (uA, vA)
    x = exitWord(zP(k), c1, e)
    xp = exitWord(zPp(k, w), c2, ep)
    E = [((t, True), (t + 1, False)) for t in range(k - 1) if t + 1 != e]
    E += [((0, False), (w, False))]
    E += exitFacts(zP(k), c1, e, uA, vA) + exitFacts(zPp(k, w), c2, ep, xA, yA)
    NE = [(uA, vA)]
    return x, xp, E, NE


def toWorld(x, xp, E, NE):
    def pos(p):
        for r, q in enumerate(x):
            if q[0] == p:
                return r
        return len(x)

    def dr(p):
        r = pos(p)
        return x[r][1] if r < len(x) else False

    ren = lambda q: (pos(q[0]), q[1] != dr(q[0]))
    return W([True] * len(x), [ren(q) for q in xp], [(ren(a), ren(b)) for a, b in E],
             [(ren(a), ren(b)) for a, b in NE])


def resolve_root(cm, atoms, roots, nodes, worlds, shapes):
    """naming tree from a class world down to the author's shape worlds; the shape worlds
    (in my numbering) and their certificates are collected in `shapes`"""
    for a in atoms:
        if cm.isSeg(a[0]):
            i, last = a[0], a[1]
            subs = []
            for parts, ch in zip(([False], [True, False] if last else [False, True]),
                                 nameChildren(cm, i, last)):
                if contra(ch):
                    STATS['dummy'] += 1
                    subs.append(('skip',))
                    continue
                atoms2 = [mapAtom(cm, i, parts, b) for b in atoms]
                subs.append(resolve_root(ch, atoms2, roots, nodes, worlds, shapes))
            STATS['name'] += 1
            return ('nname', i, last, subs[0], subs[1])
    for st, r in roots:
        if subsumes(worlds[r], cm):
            STATS['roots_used'].add(st)
            shapes.append((st, cm, translate(cm, nodes[r], nodes, worlds)))
            return ('assume',)
    raise Fail('no root matches kinds=%s xp=%s E=%s NE=%s' % (cm.kinds, cm.xp, cm.E, cm.NE))


THRESH = 300


def split_large(w, cert, out):
    """split off sub-certificates with more than THRESH moves as separate theorems ('hyp')"""
    if cert[0] == 'leaf':
        return cert, len(cert[1]) + len(cert[2]) + 1, []
    if cert[0] == 'split':
        children = [ch for (ch, _, _) in splitChildren(w, cert[1], cert[2], cert[3])]
        subs_in = cert[4]
    else:
        children = nameChildren(w, cert[1], cert[2])
        subs_in = cert[3]
    assert len(children) == len(subs_in)
    subs, size, refs = [], 1, []
    for ch, sc in zip(children, subs_in):
        if contra(ch):
            subs.append(('leaf', [], []))
            continue
        sc2, sz, rf = split_large(ch, sc, out)
        if sz > THRESH:
            out.append((ch, sc2, rf))
            subs.append(('hyp',))
            refs.append(len(out) - 1)
            size += 1
        else:
            subs.append(sc2)
            size += sz
            refs += rf
    if cert[0] == 'split':
        return ('split', cert[1], cert[2], cert[3], subs), size, refs
    return ('name', cert[1], cert[2], subs), size, refs


def l_hyps(refs):
    if not refs:
        return '[]', '(by simp)'
    names = ', '.join('x%d' % r for r in refs)
    pf = ('(by intro H hH; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hH; '
          'rcases hH with %s; exacts [%s])' % (' | '.join(['rfl'] * len(refs)),
                                              ', '.join('v%d' % r for r in refs)))
    return '[%s]' % names, pf


def l_ntree(t):
    if t[0] == 'assume':
        return '.assume'
    if t[0] == 'skip':
        return '.skip'
    return '(.name %d %s %s %s)' % (t[1], lb(t[2]), l_ntree(t[3]), l_ntree(t[4]))


def main_classes():
    src, outdir = sys.argv[2], sys.argv[3]
    files = sorted(f for f in os.listdir(src) if f.endswith('.json'))
    allcls = []
    for fn in files:
        idx = int(fn[6:8])
        data = json.load(open(os.path.join(src, fn)))
        k, e, w, c1, c2 = data['cls']
        assert cd_wf(k, e, w, c1, c2), data['cls']
        allcls.append((k, e, w, c1, c2))
        nodes = data['nodes']
        worlds = [author_world(nd['w']) for nd in nodes]
        cw = toWorld(*gworld(k, e, w, c1, c2))
        # the ends mentioned by the hypotheses of PROOF.md §5 (not the joins between consecutive
        # pieces of P, which come first in E): u, v, p1 ~ pj, the exit conditions
        njoins = len([t for t in range(k - 1) if t + 1 != e])
        facts = list(cw.NE) + list(cw.E[njoins:])
        atoms = [a for pr in facts for a in pr]
        STATS['roots_used'] = set()
        shapes = []
        top = resolve_root(cw, atoms, data['variants'], nodes, worlds, shapes)
        assert not contra(cw)
        unused = [st for st, r in data['variants'] if st not in STATS['roots_used']]
        name = 'K%02d' % idx
        with open(os.path.join(outdir, name + '.lean'), 'w') as fo:
            fo.write('import Kazazi.KL.ClassWorld\nimport %s\n\n' % CALC)
            fo.write('/-! Generated by Kazazi/tools/translate.py (class mode%s) from %s.\n'
                     '    Class %s: each shape world is checked by kernel evaluation; the naming tree\n'
                     '    reduces the class world to them. -/\n\n' % (', --ore' if ORE else '', fn, data['cls']))
            fo.write('namespace Kazazi.%s.%s\nopen Kazazi.Calc Kazazi.KL\n\n' % (CERTNS, name))
            items, shape_idx = [], []
            for (st, sw, sc) in shapes:
                sc2, sz, rf = split_large(sw, sc, items)
                items.append((sw, sc2, rf))
                shape_idx.append(len(items) - 1)
            for t, (iw, ic, rf) in enumerate(items):
                hl, hp = l_hyps(rf)
                fo.write('def x%d : World := %s\n\n' % (t, l_world(iw)))
                fo.write('def c%d : Cert := %s\n\n' % (t, l_cert(ic)))
                fo.write('theorem v%d : %s x%d :=\n  %s %s %s c%d x%d (by decide +kernel)\n\n'
                         % (t, VALID, t, CHECK_SOUND, hl, hp, t, t))
            STATS['items'] = STATS.get('items', 0) + len(items)
            fo.write('def d : CD := ⟨%d, %d, %d, %d, %d⟩\n\n' % (k, e, w, c1, c2))
            fo.write('def shapes : List World := [%s]\n\n' % ', '.join('x%d' % t for t in shape_idx))
            fo.write('theorem shapes_valid : ∀ H ∈ shapes, %s H := by\n  intro H hH\n' % VALID +
                     '  simp only [shapes, List.mem_cons, List.mem_nil_iff, or_false] at hH\n'
                     '  rcases hH with %s\n' % ' | '.join(['rfl'] * len(shapes)))
            for t in shape_idx:
                fo.write('  · exact v%d\n' % t)
            fo.write('\ndef top : NTree := %s\n\n' % l_ntree(top))
            fo.write('theorem ok : %s (toWorld (gworld d)) :=\n'
                     '  %s shapes shapes_valid top _ (by decide +kernel) (by decide +kernel)\n\n'
                     % (VALID, CHECKN_VALID))
            fo.write('end Kazazi.%s.%s\n' % (CERTNS, name))
        print(fn, data['cls'], 'unused roots', unused, {k2: v for k2, v in STATS.items() if k2 != 'roots_used'}, flush=True)
    names = ['K%02d' % int(fn[6:8]) for fn in files]
    with open(os.path.join(outdir, '..', 'KL', CLASSES + '.lean'), 'w') as fo:
        fo.write('import Kazazi.KL.ClassWorld\nimport %s\n' % CALC)
        for nm in names:
            fo.write('import Kazazi.%s.%s\n' % (CERTNS, nm))
        fo.write('''
/-! Generated by Kazazi/tools/translate.py (class mode%s).

The 84 classes of PROOF.md §5, the completeness of this list for `CD.wf` (by kernel evaluation over
the box `k, e, w, c1, c2 < 6`), and the validity of every class world (one kernel-checked
certificate per class, in `Kazazi/%s/`). -/

namespace Kazazi.KL

open Kazazi.Calc

universe u

''' % (', --ore: Ore split rule, `ValidOre`' if ORE else '', CERTNS))
        fo.write('def %s : List CD := [%s]\n\n' % (CL, ', '.join('⟨%d, %d, %d, %d, %d⟩' % c for c in allcls)))
        fo.write('''set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 1000 in
theorem %(cl)s_complete : ∀ k < 6, ∀ e < 6, ∀ w < 6, ∀ c1 < 6, ∀ c2 < 6,
    CD.wf ⟨k, e, w, c1, c2⟩ = true → (⟨k, e, w, c1, c2⟩ : CD) ∈ %(cl)s := by
  decide +kernel

theorem %(cl)s_covers : ∀ d ∈ %(cl)s, covers (gworld d) = true := by
  decide +kernel

theorem %(cl)s_valid : ∀ d ∈ %(cl)s, %(valid)s.{u} (toWorld (gworld d)) := by
  intro d hd
  simp only [%(cl)s, List.mem_cons, List.mem_nil_iff, or_false] at hd
''' % dict(cl=CL, valid=VALID))
        fo.write('  rcases hd with %s\n' % ' | '.join(['rfl'] * len(names)))
        for nm in names:
            fo.write('  · exact Kazazi.%s.%s.ok\n' % (CERTNS, nm))
        fo.write('\nend Kazazi.KL\n')
    # every well-formed class in the box k <= 5 is one of the 84
    box = [(k, e, w, c1, c2) for k in range(6) for e in range(6) for w in range(6)
           for c1 in range(6) for c2 in range(6) if cd_wf(k, e, w, c1, c2)]
    print('wf classes in box:', len(box), 'certified:', len(allcls), 'equal sets:', sorted(box) == sorted(allcls))


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == '--classes':
    main_classes()
