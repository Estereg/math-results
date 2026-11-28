"""Translate the certificates of the paper's §10 (Theorems A and C) into Lean terms.

UNTRUSTED: this script only produces hints. Everything it emits is re-checked by the Lean kernel
(`Kazazi.Calc.checkA`, `Kazazi.Calc.checkM`, proved sound in Kazazi/L3/Calc.lean). It reuses the
Python mirror of the Lean calculus in translate.py.

usage:
  python3 -I translate_l3.py thmA TABLE OUT.lean
      TABLE = research-k3/tables/KL_piece_chains.txt; writes Kazazi/L3/ClassesA.lean
  python3 -I translate_l3.py pure K MODE PKL OUTDIR
      K = 1, 2 or 3: the step (L_{K-1}) => (L_K); MODE = none | dirac | ore;
      PKL = research-k3/out_pure_L{K}{,_ore}.pkl (not read for K = 1);
      writes OUTDIR/P*.lean and OUTDIR/Index.lean
"""
import importlib.util, itertools, os, pickle, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ARGS = list(sys.argv[1:])
sys.argv = [sys.argv[0], '--classes']   # translate.py reads sys.argv at import time
spec = importlib.util.spec_from_file_location('translate', os.path.join(HERE, 'translate.py'))
tr = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tr)
W = tr.W
sys.setrecursionlimit(100000)


class Fail(Exception):
    pass


# ----------------------------------------------------------------- mirror of Kazazi/L3/Chain.lean
def consec(w, s):
    return [(w.lastAtom(s[t]), w.firstAtom(s[t + 1])) for t in range(len(s) - 1)]


def isArr(w, z):
    return sorted(p[0] for p in z) == list(range(w.size()))


def validArr(w, z):
    K = w.known()
    return isArr(w, z) and all(tr.pairIn(a, b, K) for a, b in consec(w, z))


def jdist(w, a, b):
    jb = consec(w, b)
    return sum(1 for (x, y) in consec(w, a) if not tr.pairIn(x, y, jb))


def same_junctions(w, a, b):
    return jdist(w, a, b) == 0 and jdist(w, b, a) == 0


def fix_ends(w, zs):
    """replace the first and last arrangement by X and X' exactly (they must have the same
    junctions, e.g. differ by reversal or by the flags of points)"""
    zs = [tuple(z) for z in zs]
    if not same_junctions(w, zs[0], w.xArr()) or not isArr(w, zs[0]):
        raise Fail('chain does not start at X: %r' % (zs[0],))
    if not same_junctions(w, zs[-1], w.xp) or not isArr(w, zs[-1]):
        raise Fail('chain does not end at X\': %r vs %r' % (zs[-1], w.xp))
    if len(zs) == 1:
        zs = [w.xArr(), w.xp] if w.xArr() != tuple(w.xp) else [w.xArr()]
    else:
        zs[0] = w.xArr()
        zs[-1] = tuple(w.xp)
    return zs


def check_chain(w, k, zs):
    if tuple(zs[0]) != w.xArr() or tuple(zs[-1]) != tuple(w.xp):
        raise Fail('ends')
    for z in zs:
        if not validArr(w, z):
            raise Fail('invalid arrangement %r in %r' % (z, w.xp))
    for a, b in zip(zs, zs[1:]):
        if jdist(w, a, b) > k:
            raise Fail('step of junction distance %d > %d' % (jdist(w, a, b), k))


def lb(b):
    return 'true' if b else 'false'


def l_arr(z):
    return '[%s]' % ','.join(tr.l_item(p) for p in z)


def l_chain(zs):
    return '[%s]' % ', '.join(l_arr(z) for z in zs)


# ----------------------------------------------------------------- Theorem A
def parse_table(fn):
    rows = []
    lines = open(fn).read().split('\n')
    t = 0
    while t < len(lines):
        ln = lines[t]
        m = re.match(r'\s*(\d+) \((\d), (\d), (\d), (\d), (\d)\) (.*)$', ln)
        if not m:
            t += 1
            continue
        idx = int(m.group(1))
        cls = tuple(int(m.group(i)) for i in range(2, 7))
        rest = m.group(7)
        if 'no piece-level chain' in rest:
            single = eval(lines[t + 1].split(':', 1)[1].replace('->', ','))
            detach = eval(lines[t + 2].split(':', 1)[1].replace('->', ','))
            rows.append((idx, cls, ('refined', [list(z) for z in single], [list(z) for z in detach])))
            t += 3
            continue
        chain = rest.split(':', 1)[1]
        arrs = []
        for part in chain.split('->'):
            toks = part.strip().strip('()').split()
            arrs.append([(int(x[1:].rstrip("'")) - 1, x.endswith("'")) for x in toks])
        rows.append((idx, cls, ('plain', arrs)))
        t += 1
    return rows


def thmA(table, out):
    rows = parse_table(table)
    assert len(rows) == 84, len(rows)
    entries = []
    nchains = 0
    for idx, cls, ent in rows:
        k, e, w_, c1, c2 = cls
        assert tr.cd_wf(*cls)
        x, xp, E, NE = tr.gworld(*cls)
        cw = tr.toWorld(x, xp, E, NE)
        pos = {q[0]: r for r, q in enumerate(x)}
        dr = {q[0]: q[1] for q in x}
        ren = lambda q: (pos[q[0]], q[1] != dr[q[0]])
        if ent[0] == 'plain':
            zs = fix_ends(cw, [[ren(q) for q in z] for z in ent[1]])
            check_chain(cw, 3, zs)
            assert len(zs) <= 4
            entries.append((cls, '(.chain %s)' % l_chain(zs)))
            nchains += 1
            continue
        j = w_                      # the piece K_{cw+1} starts at the target w = p_j
        i, dj = pos[j], dr[j]
        last = dj                   # w is the last atom of item i (in X direction) iff K_j is reversed in X
        ch1, ch2 = tr.nameChildren(cw, i, last)
        # |K_j| = 1: same numbering, item i is now a point
        z1 = fix_ends(ch1, [[ren(q) for q in z] for z in ent[1]])
        check_chain(ch1, 3, z1)

        def ren2(q):
            u, r = q
            if u == j:              # the point w
                return (i + 1 if dj else i, False)
            if u == j + 1:          # the rest K°, a segment
                return (i if dj else i + 1, r != dj)
            p = u if u < j else u - 1
            return (tr.shiftIdx(i, 2, pos[p]), r != dr[p])
        z2 = fix_ends(ch2, [[ren2(q) for q in z] for z in ent[2]])
        check_chain(ch2, 3, z2)
        assert len(z1) <= 4 and len(z2) <= 4 and not tr.contra(ch1) and not tr.contra(ch2)
        entries.append((cls, '(.name %d %s (.chain %s) (.chain %s))' % (i, lb(last), l_chain(z1), l_chain(z2))))
        nchains += 2
    with open(out, 'w') as fo:
        fo.write('''import Kazazi.KL.ClassWorld
import Kazazi.L3.Calc

/-! Generated by Kazazi/tools/translate_l3.py (thmA) from
research-k3/tables/KL_piece_chains.txt: the 88 chains of Theorem A (paper, Appendix A), one entry per
class, translated to the class worlds `toWorld (gworld d)` of `Kazazi/KL/ClassWorld.lean`.

* `tableA`: the 84 classes with their chain certificates. For the classes 60, 61, 82, 83 the
  certificate first applies the naming rule to the piece that starts at `w = p_j`: one child for
  `|K| = 1`, one for `K = (w, K°)`.
* `classListA_complete`: every class satisfying `CD.wf` with entries `< 6` is in the table (kernel
  evaluation over the box, as `classList_complete` of `KL/Classes.lean`, which is not imported here).
* `tableA_ok`: every certificate is accepted by `checkA 3 3` (kernel evaluation). -/

namespace Kazazi.KL

open Kazazi.Calc

universe u

''')
        fo.write('def tableA : List (CD × ACert) := [\n  %s]\n\n' % ',\n  '.join(
            '(⟨%d, %d, %d, %d, %d⟩, %s)' % (cls + (c,)) for cls, c in entries))
        fo.write('''def classListA : List CD := tableA.map Prod.fst

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 1000 in
theorem classListA_complete : ∀ k < 6, ∀ e < 6, ∀ w < 6, ∀ c1 < 6, ∀ c2 < 6,
    CD.wf ⟨k, e, w, c1, c2⟩ = true → (⟨k, e, w, c1, c2⟩ : CD) ∈ classListA := by
  decide +kernel

theorem classListA_covers : ∀ d ∈ classListA, covers (gworld d) = true := by
  decide +kernel

theorem tableA_check : (tableA.all fun p => checkA 3 3 (toWorld (gworld p.1)) p.2) = true := by
  decide +kernel

theorem tableA_ok : ∀ d ∈ classListA, ChainOK.{u} 3 3 (toWorld (gworld d)) := by
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
  exact checkA_sound 3 3 p.2 _ (List.all_eq_true.1 tableA_check p hp)

end Kazazi.KL
''')
    print('thmA: %d classes, %d chains written to %s' % (len(entries), nchains, out))


# ----------------------------------------------------------------- Theorem C: pure worlds
class RestrictedUnpickler(pickle.Unpickler):
    """only plain builtin containers (the certificates contain nothing else)"""
    OK = {('builtins', n) for n in ('set', 'frozenset', 'tuple', 'list', 'dict')}

    def find_class(self, module, name):
        if (module, name) in self.OK:
            import builtins
            return getattr(builtins, name)
        raise pickle.UnpicklingError('forbidden global %s.%s' % (module, name))


def load_pickle(fn):
    with open(fn, 'rb') as f:
        return RestrictedUnpickler(f).load()


def pyw(w):
    kinds, Xp, E, NE = w
    return tr.author_world({'kinds': kinds, 'Xp': Xp, 'E': sorted(E), 'NE': sorted(NE)})


def sym_relabel(w, op):
    """the claim X ~ X' is invariant under reversing X and exchanging X, X'; returns the relabelled
    author world and the relabelling of arrangements"""
    kinds, Xp, E, NE = w
    n = len(kinds)
    X = [(i, 1) for i in range(n)]

    def rv(s):
        return [(i, -d) for (i, d) in reversed(s)]
    base, other = {'id': (X, list(Xp)), 'revX': (rv(X), list(Xp)), 'swap': (list(Xp), X),
                   'swaprev': (rv(list(Xp)), X)}[op]
    lab, fl = {}, {}
    for p, (i, d) in enumerate(base):
        lab[i] = p
        fl[i] = d
    nk = tuple(kinds[i] for (i, d) in base)

    def rel(z):
        return tuple((lab[i], d * fl[i] if kinds[i] == 's' else 1) for (i, d) in z)
    nw = (nk, rel(other), frozenset(tuple(sorted((lab[a], lab[b]))) for (a, b) in E),
          frozenset(tuple(sorted((lab[a], lab[b]))) for (a, b) in NE))
    return nw, rel, lab


def sym_tree(t, op, memo):
    key = (id(t), op)
    if key in memo:
        return memo[key]
    w = t[1]
    nw, rel, lab = sym_relabel(w, op)
    if t[0] == 'leaf':
        ch = [rel(z) for z in t[2]]
        if op in ('swap', 'swaprev'):
            ch = ch[::-1]
        out = ('leaf', nw, ch)
    else:
        _, _, Y, c, c2, children = t
        out = ('go', nw, rel(Y), c if c == 'A' else lab[c], c2 if c2 == 'B' else lab[c2],
               [(d, sym_tree(ch, op, memo)) for (d, ch) in children])
    memo[key] = out
    return out


STAT = dict(chain=0, steps=0, split=0, name=0, dummy=0, moves=0, trivial=0)
DUMMY = ('chain', [])


def translate_m(wm, node, level):
    if node[0] == 'leaf':
        zs = fix_ends(wm, [tr.author_arr(wm, z) for z in node[2]])
        check_chain(wm, level, zs)
        STAT['chain'] += 1
        STAT['steps'] += len(zs) - 1
        return ('chain', zs)
    _, _, Y, c, c2, children = node
    Y = tr.author_arr(wm, Y)
    c = wm.firstAtom(Y[0]) if c == 'A' else (c, False)
    c2 = wm.lastAtom(Y[-1]) if c2 == 'B' else (c2, False)
    ach = [(pyw(ch[1]), ch) for (_, ch) in children]
    subs = []
    for (cm, cc, cc2) in tr.splitChildren(wm, Y, c, c2):
        if tr.contra(cm):
            STAT['dummy'] += 1
            subs.append(DUMMY)
            continue
        newE = list(cm.E[len(wm.E):])
        atoms = [cc, cc2] + [a for pr in newE for a in pr]
        subs.append(resolve_m(cm, atoms, ach, level))
    STAT['split'] += 1
    return ('split', Y, c, c2, subs)


def resolve_m(cm, atoms, ach, level):
    for a in atoms:
        if cm.isSeg(a[0]):
            i, last = a
            subs = []
            for parts, ch in zip(([False], [True, False] if last else [False, True]),
                                 tr.nameChildren(cm, i, last)):
                if tr.contra(ch):
                    STAT['dummy'] += 1
                    subs.append(DUMMY)
                    continue
                subs.append(resolve_m(ch, [tr.mapAtom(cm, i, parts, b) for b in atoms], ach, level))
            STAT['name'] += 1
            return ('name', i, last, subs)
    for wa, na in ach:
        if tr.subsumes(wa, cm):
            return translate_m(cm, na, level)
    raise Fail('no author child matches kinds=%s xp=%s E=%s NE=%s' % (cm.kinds, cm.xp, cm.E, cm.NE))


def moves_leaf(w, depth=4):
    """breadth-first search for a move leaf (Calc/Leaf.lean): moves from X and from X' to a common
    arrangement (up to reversal)"""
    K = w.known()

    def nbrs(s):
        for kind in ('bb', 'rot'):
            for f in (False, True):
                for k in range(1, len(s)):
                    r = tr.applyMv(w, K, (kind, f, k), s)
                    if r is not None:
                        yield (kind, f, k), r
    A = {w.xArr(): []}
    B = {tuple(w.xp): []}
    for _ in range(depth + 1):
        for a, ma in A.items():
            for b, mb in B.items():
                if a == b or a == w.revArr(b):
                    return ma, mb
        for D in (A, B):
            for s0, m in list(D.items()):
                for mv, r in nbrs(s0):
                    if r not in D:
                        D[r] = m + [mv]
    raise Fail('no move leaf for %r' % (w.xp,))


def pure_atoms(gw):
    js = consec(gw, gw.xArr()) + consec(gw, gw.xp)
    return [a for pr in js for a in pr]


def shape_cert(cm, level, roots, K):
    if tr.contra(cm):
        STAT['dummy'] += 1
        return DUMMY
    if jdist(cm, cm.xArr(), cm.xp) <= level:
        STAT['trivial'] += 1
        zs = [cm.xArr(), tuple(cm.xp)] if cm.xArr() != tuple(cm.xp) else [cm.xArr()]
        return ('chain', zs)
    if K == 1:
        m1, m2 = moves_leaf(cm)
        STAT['moves'] += len(m1) + len(m2)
        return ('moves', m1, m2)
    for op, wa, tree in roots:
        if tr.subsumes(wa, cm):
            return translate_m(cm, tree(), level)
    raise Fail('no pure root matches kinds=%s xp=%s' % (cm.kinds, cm.xp))


def name_tree(cm, atoms, leaf):
    for a in atoms:
        if cm.isSeg(a[0]):
            i, last = a
            subs = []
            for parts, ch in zip(([False], [True, False] if last else [False, True]),
                                 tr.nameChildren(cm, i, last)):
                if tr.contra(ch):
                    STAT['dummy'] += 1
                    subs.append(DUMMY)
                    continue
                subs.append(name_tree(ch, [tr.mapAtom(cm, i, parts, b) for b in atoms], leaf))
            STAT['name'] += 1
            return ('name', i, last, subs)
    return leaf(cm)


def signed_perms(t):
    for perm in itertools.permutations(range(t)):
        for fl in itertools.product((False, True), repeat=t):
            yield tuple(zip(perm, fl))


def flipAll(pi):
    return tuple(reversed([(i, not d) for (i, d) in pi]))


def mcert_children(w, c):
    if c[0] == 'split':
        return [ch for (ch, _, _) in tr.splitChildren(w, c[1], c[2], c[3])], c[4]
    return tr.nameChildren(w, c[1], c[2]), c[3]


def msize(c):
    if c[0] == 'chain':
        return 1 + len(c[1])
    if c[0] == 'moves':
        return 1 + len(c[1]) + len(c[2])
    if c[0] == 'hyp':
        return 1
    subs = c[4] if c[0] == 'split' else c[3]
    return 1 + sum(msize(s_) for s_ in subs)


def split_large_m(w, cert, out, thresh):
    """split off sub-certificates larger than `thresh` as separate theorems (`.hyp`)"""
    if cert[0] in ('chain', 'moves', 'hyp'):
        return cert, msize(cert), []
    children, subs_in = mcert_children(w, cert)
    assert len(children) == len(subs_in)
    subs, size, refs = [], 1, []
    for ch, sc in zip(children, subs_in):
        if tr.contra(ch):
            subs.append(DUMMY)
            continue
        sc2, sz, rf = split_large_m(ch, sc, out, thresh)
        if sz > thresh:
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


def l_mcerts(subs):
    out = '.nil'
    for s_ in reversed(subs):
        out = '(.cons %s %s)' % (l_mcert(s_), out)
    return out


def l_mcert(c):
    if c[0] == 'hyp':
        return '.hyp'
    if c[0] == 'chain':
        return '(.chain %s)' % l_chain(c[1])
    if c[0] == 'moves':
        return '(.moves [%s] [%s])' % (','.join(tr.l_mv(m) for m in c[1]),
                                      ','.join(tr.l_mv(m) for m in c[2]))
    if c[0] == 'split':
        return '(.split [%s] %s %s %s)' % (','.join(tr.l_item(p) for p in c[1]), tr.l_atom(c[2]),
                                          tr.l_atom(c[3]), l_mcerts(c[4]))
    return '(.name %d %s %s)' % (c[1], lb(c[2]), l_mcerts(c[3]))


def l_pi(pi):
    return '[%s]' % ','.join(tr.l_item(p) for p in pi)


INDEX_DOC = """
/-! Generated by Kazazi/tools/translate_l3.py (pure %(K)d %(mode)s).

The step (L_%(km)d) => (L_%(K)d) of Theorem C (paper, section 10.4) in M_%(lv)d, split mode `%(mode)s`.
`certList` lists one signed permutation of each pair {pi, flipAll pi}; `cover` checks by kernel
evaluation that every signed permutation of at most %(tmax)d blocks is covered; `valid` collects the
kernel-checked certificates; `step` is the hypothesis of `lk_succ`. -/

namespace Kazazi.L3Cert.%(ns)s
open Kazazi Kazazi.Calc Kazazi.KL

universe u

"""

INDEX_END = """
theorem step : ∀ t < %(lim)d, 1 ≤ t → ∀ π ∈ signedPerms t,
    ValidM.{u} %(m)s %(lv)d (pureW t π) ∨ ValidM.{u} %(m)s %(lv)d (pureW t (flipAll π)) := by
  intro t ht h1 π hπ
  rcases cover t ht h1 π hπ with h | h
  · exact Or.inl (valid _ h)
  · exact Or.inr (valid _ h)

end Kazazi.L3Cert.%(ns)s
"""


def pure(K, mode, pkl, outdir, budget, thresh):
    level = K - 1
    tr.ORE = (mode == 'ore')
    modeL = '.' + mode
    roots = []
    if K > 1:
        data = load_pickle(pkl)
        for r in data:
            if r[3] is None:
                raise Fail('open pure world in %s' % pkl)
            for op in ('id', 'revX', 'swap', 'swaprev'):
                memo = {}
                nw, _, _ = sym_relabel(r[3][1], op)
                roots.append((op, pyw(nw), (lambda t=r[3], o=op, m=memo: sym_tree(t, o, m))))
    reps = []
    for t in range(1, K + 2):
        seen = set()
        for pi in signed_perms(t):
            if flipAll(pi) in seen:
                continue
            seen.add(pi)
            reps.append((t, pi))
    items = []
    for t, pi in reps:
        gw = tr.toWorld(tr.zP(t), list(pi), [], [])
        top = name_tree(gw, pure_atoms(gw), lambda cm: shape_cert(cm, level, roots, K))
        items.append((t, pi, gw, top))
    os.makedirs(outdir, exist_ok=True)
    groups, cur, cursz = [], [], 0
    for it in items:
        sz = msize(it[3])
        if cur and cursz + sz > budget:
            groups.append(cur)
            cur, cursz = [], 0
        cur.append(it)
        cursz += sz
    if cur:
        groups.append(cur)
    stepns = os.path.basename(os.path.normpath(outdir))
    names, oks = [], []
    for gi, grp in enumerate(groups):
        name = 'P%02d' % gi
        names.append(name)
        with open(os.path.join(outdir, name + '.lean'), 'w') as fo:
            fo.write('import Kazazi.L3.Pure\n\n')
            fo.write('/-! Generated by Kazazi/tools/translate_l3.py (pure %d %s). Pure worlds of the step\n'
                     '    (L_%d) => (L_%d), checked in M_%d by kernel evaluation. -/\n\n'
                     % (K, mode, K - 1, K, level))
            fo.write('namespace Kazazi.L3Cert.%s.%s\nopen Kazazi Kazazi.Calc Kazazi.KL\n\n' % (stepns, name))
            sub, tops = [], []
            for (t, pi, gw, top) in grp:
                top2, sz, rf = split_large_m(gw, top, sub, thresh)
                tops.append((t, pi, top2, rf))
            for j, (iw, ic, rf) in enumerate(sub):
                hl, hp = tr.l_hyps(rf)
                fo.write('def x%d : World := %s\n\n' % (j, tr.l_world(iw)))
                fo.write('def c%d : MCert := %s\n\n' % (j, l_mcert(ic)))
                fo.write('theorem v%d : ValidM %s %d x%d :=\n  checkM_sound %s %d %s %s c%d x%d (by decide +kernel)\n\n'
                         % (j, modeL, level, j, modeL, level, hl, hp, j, j))
            for j, (t, pi, top2, rf) in enumerate(tops):
                hl, hp = tr.l_hyps(rf)
                fo.write('def t%d : MCert := %s\n\n' % (j, l_mcert(top2)))
                fo.write('theorem ok%d : ValidM %s %d (pureW %d %s) :=\n  checkM_sound %s %d %s %s t%d _ (by decide +kernel)\n\n'
                         % (j, modeL, level, t, l_pi(pi), modeL, level, hl, hp, j))
                oks.append((t, pi, 'Kazazi.L3Cert.%s.%s.ok%d' % (stepns, name, j)))
            fo.write('end Kazazi.L3Cert.%s.%s\n' % (stepns, name))
    with open(os.path.join(outdir, 'Index.lean'), 'w') as fo:
        fo.write('import Kazazi.L3.Pure\n')
        for nm in names:
            fo.write('import Kazazi.L3Cert.%s.%s\n' % (stepns, nm))
        fo.write(INDEX_DOC % dict(K=K, km=K - 1, lv=level, mode=mode, tmax=K + 1, ns=stepns))
        fo.write('def certList : List (Nat × List Item) := [\n  %s]\n\n' % ',\n  '.join(
            '(%d, %s)' % (t, l_pi(pi)) for (t, pi, _) in oks))
        fo.write('set_option synthInstance.maxHeartbeats 1000000 in\n'
                 'set_option synthInstance.maxSize 1000 in\n'
                 'theorem cover : ∀ t < %d, 1 ≤ t → ∀ π ∈ signedPerms t,\n'
                 '    (t, π) ∈ certList ∨ (t, flipAll π) ∈ certList := by\n  decide +kernel\n\n' % (level + 3))
        fo.write('set_option maxRecDepth 100000 in\n'
                 'theorem valid : ∀ p ∈ certList, ValidM.{u} %s %d (pureW p.1 p.2) := by\n' % (modeL, level))
        term = '(fun _ h => absurd h List.not_mem_nil)'
        for (_, _, nm) in reversed(oks):
            term = '(List.forall_mem_cons.2 ⟨%s, %s⟩)' % (nm, term)
        fo.write('  unfold certList\n  exact %s\n' % term)
        fo.write(INDEX_END % dict(lim=level + 3, m=modeL, lv=level, ns=stepns))
    print('pure K=%d %s: %d representatives, %d modules' % (K, mode, len(items), len(groups)), STAT)


if __name__ == '__main__':
    if ARGS[0] == 'thmA':
        thmA(ARGS[1], ARGS[2])
    elif ARGS[0] == 'pure':
        K, mode, pkl, outdir = int(ARGS[1]), ARGS[2], ARGS[3], ARGS[4]
        budget = int(ARGS[5]) if len(ARGS) > 5 else 4000
        thresh = int(ARGS[6]) if len(ARGS) > 6 else 300
        pure(K, mode, pkl, outdir, budget, thresh)
