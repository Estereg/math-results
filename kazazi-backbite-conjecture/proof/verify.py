#!/usr/bin/env python3
"""Clean-room verifier of the certificates in certs/ (imports nothing from prover.py / prover2.py / cert.py).

A certificate node is
   ('goal', world, chainX, chainXp)   or   ('go', world, Y, c, c2, [(description, childnode), ...])
world = (kinds, Xp, E, NE):  kinds[i] in {'v','s'} for the items 0..k-1 of X (in the order of X, all in + direction),
        Xp = tuple of (item, dir), E / NE = sets of pairs (i<j) of named vertices.

What is verified, deterministically, for every node of every certificate:
 goal node: chainX starts at X, chainXp starts at X', they end at the same arrangement (up to reversal), and each step
            is a legal move:   backbite: the first vertex a of the arrangement is a named vertex, some later item y
            (not the second item) is a named vertex with {a,y} in E, and the new arrangement is
            reverse(everything before y) followed by y and the rest   (or the mirror image at the last vertex);
            rotation: first and last items are named vertices, adjacent in E, and the new arrangement is a cyclic shift.
 go node:   Y is an arrangement of all items; c (c2) is a named vertex or 'A' ('B') = first (last) vertex of Y.
            The verifier enumerates by itself every case of the statement
                  c ~ y_1   or   c' ~ y_n   or   exists i:  c ~ y_{i+1} and c' ~ y_i
            (position of the pair y_i,y_{i+1} relative to the items; lengths of the affected segments), builds for
            each case the refined world and its set of facts, and checks that either the facts are contradictory or
            some child world of the certificate is IMPLIED by the case (same items, same X', child's E and NE
            contained in the facts of the case).  Then the children are verified recursively.
 root:      the root world must be one of the worlds produced by gen_lemmas.build for its class (checked by the
            caller with --roots, which imports gen_lemmas only for this purpose).
"""
import sys, pickle, gzip, glob

def norm(e):
    a, b = e
    return (a, b) if a < b else (b, a)

def revarr(kinds, arr):
    return tuple((i, (-d if kinds[i] == 's' else 1)) for (i, d) in reversed(arr))

def same(kinds, a, b):
    a = tuple((i, d if kinds[i] == 's' else 1) for (i, d) in a)
    b = tuple((i, d if kinds[i] == 's' else 1) for (i, d) in b)
    return a == b or a == revarr(kinds, b)

def legal_step(kinds, E, p, q):
    k = len(p)
    if same(kinds, p, q): return True
    for pp in (tuple(p), revarr(kinds, p)):
        a = pp[0][0]
        if kinds[a] != 'v': continue
        for j in range(2, k):
            y = pp[j][0]
            if kinds[y] == 'v' and norm((a, y)) in E:
                if same(kinds, revarr(kinds, pp[:j]) + pp[j:], q): return True
        b = pp[-1][0]
        if kinds[b] == 'v' and norm((a, b)) in E:
            for j in range(1, k):
                if same(kinds, pp[j:] + pp[:j], q): return True
    return False

class Bad(Exception): pass

# ------------------------------------------------------------------ refinement machinery (own implementation)
class W:
    """mutable world with stable ids"""
    def __init__(self, world):
        kinds, Xp, E, NE = world
        self.kind = {i: kinds[i] for i in range(len(kinds))}
        self.X = list(range(len(kinds)))
        self.Xp = [(i, d) for (i, d) in Xp]
        self.E = set(E); self.NE = set(NE)
        self.n = len(kinds)
    def clone(self):
        o = W.__new__(W)
        o.kind = dict(self.kind); o.X = list(self.X); o.Xp = list(self.Xp); o.E = set(self.E); o.NE = set(self.NE); o.n = self.n
        return o
    def fresh(self, kind):
        i = self.n; self.n += 1; self.kind[i] = kind; return i
    def split(self, seg, parts_plus, Y):
        """replace segment seg by parts_plus (ids, in + direction); returns Y rewritten"""
        assert self.kind[seg] == 's'
        del self.kind[seg]
        pos = self.X.index(seg); self.X[pos:pos + 1] = parts_plus
        def rw(arr):
            out = []
            for (i, d) in arr:
                if i != seg: out.append((i, d))
                else:
                    seq = parts_plus if d == 1 else parts_plus[::-1]
                    out.extend((j, d) for j in seq)
            return out
        self.Xp = rw(self.Xp)
        return rw(Y)
    def facts(self):
        """returns (kinds, Xp, E, NE) relabelled by position in X, with path edges of X and X' added"""
        lab = {i: p for p, i in enumerate(self.X)}
        kinds = tuple(self.kind[i] for i in self.X)
        Xp = tuple((lab[i], d if self.kind[i] == 's' else 1) for (i, d) in self.Xp)
        E = {norm((lab[a], lab[b])) for (a, b) in self.E}
        NE = {norm((lab[a], lab[b])) for (a, b) in self.NE}
        for arr in ([(i, 1) for i in range(len(kinds))], Xp):
            for t in range(len(arr) - 1):
                a, b = arr[t][0], arr[t + 1][0]
                if kinds[a] == 'v' and kinds[b] == 'v': E.add(norm((a, b)))
        return kinds, Xp, E, NE

def end_variants(w, Y, left):
    """name the first (left) / last vertex of Y.  yields (world, Y, vertex id)"""
    idx = 0 if left else len(Y) - 1
    i, d = Y[idx]
    if w.kind[i] == 'v':
        yield w, Y, i; return
    # the segment consists of exactly one vertex
    w1 = w.clone(); w1.kind[i] = 'v'
    yield w1, [(j, (1 if j == i else dd)) for (j, dd) in Y], i
    # the segment has at least two vertices: split off its first / last vertex in the direction of Y
    w2 = w.clone(); v = w2.fresh('v'); r = w2.fresh('s')
    in_Y_order = [v, r] if left else [r, v]
    Y2 = w2.split(i, in_Y_order if d == 1 else in_Y_order[::-1], Y)
    yield w2, Y2, v

ORE = False     # --ore: Lemma 1 may only be applied to distinct vertices c, c' in the case c !~ c' (Ore's condition)

def cases(world, Y, c, c2):
    """yields (kinds, Xp, E, NE) for every case of (GO); E/NE are the facts of the case"""
    w0 = W(world); Y0 = [(i, d) for (i, d) in Y]
    starts = [(w0, Y0, c, c2)]
    if c == 'A':
        starts = [(w, Yv, v, cc2) for (w0_, Y_, _, cc2) in starts for (w, Yv, v) in end_variants(w0_, Y_, True)]
    if c2 == 'B':
        starts = [(w, Yv, cc, v) for (w0_, Y_, cc, _) in starts for (w, Yv, v) in end_variants(w0_, Y_, False)]
    for (w, Yl, cv, c2v) in starts:
        n = len(Yl)
        assert w.kind[cv] == 'v' and w.kind[c2v] == 'v'
        if ORE:
            if cv == c2v: raise Bad('Ore mode: c = c\' is not allowed')
            kk, xx, EE, NN = w.facts(); lab = {i: p for p, i in enumerate(w.X)}
            pr = norm((lab[cv], lab[c2v]))
            if pr in EE: raise Bad('Ore mode: c ~ c\' is known, the rule does not apply')
            if pr not in NN:
                w1 = w.clone(); w1.E.add(norm((cv, c2v))); yield w1.facts()      # the case c ~ c'
                w = w.clone(); w.NE.add(norm((cv, c2v)))                          # from now on c !~ c'
        # alpha: c ~ y_1
        for (wa, Ya, y1) in end_variants(w, Yl, True):
            if y1 != cv:
                wa = wa.clone(); wa.E.add(norm((cv, y1))); yield wa.facts()
        # beta: c' ~ y_n
        for (wb, Yb, yn) in end_variants(w, Yl, False):
            if yn != c2v:
                wb = wb.clone(); wb.E.add(norm((c2v, yn))); yield wb.facts()
        # gamma: c !~ y_1, c' !~ y_n (recorded when y_1 / y_n are named), and a pair (x, x') of consecutive vertices of Y
        wg = w.clone()
        f = Yl[0][0]; l = Yl[-1][0]
        if wg.kind[f] == 'v' and f != cv: wg.NE.add(norm((cv, f)))
        if wg.kind[l] == 'v' and l != c2v: wg.NE.add(norm((c2v, l)))
        for g in range(n):
            i, d = Yl[g]
            # (1) pair inside the segment i
            if wg.kind[i] == 's':
                for hasL in (False, True):
                    for hasR in (False, True):
                        w3 = wg.clone(); p = w3.fresh('v'); q = w3.fresh('v')
                        seq = ([w3.fresh('s')] if hasL else []) + [p, q] + ([w3.fresh('s')] if hasR else [])
                        w3.split(i, seq if d == 1 else seq[::-1], Yl)
                        w3.E.add(norm((cv, q))); w3.E.add(norm((c2v, p)))
                        yield w3.facts()
            # (2) pair = (last vertex of item g, first vertex of item g+1)
            if g + 1 < n:
                j, dj = Yl[g + 1]
                left_opts = ['named'] if wg.kind[i] == 'v' else ['one', 'more']
                right_opts = ['named'] if wg.kind[j] == 'v' else ['one', 'more']
                for lo in left_opts:
                    for ro in right_opts:
                        w3 = wg.clone(); Y3 = list(Yl)
                        if lo == 'named': x = i
                        elif lo == 'one': w3.kind[i] = 'v'; x = i
                        else:
                            x = w3.fresh('v'); r = w3.fresh('s')
                            Y3 = w3.split(i, [r, x] if d == 1 else [x, r], Y3)
                        if ro == 'named': x2 = j
                        elif ro == 'one': w3.kind[j] = 'v'; x2 = j
                        else:
                            x2 = w3.fresh('v'); r = w3.fresh('s')
                            Y3 = w3.split(j, [x2, r] if dj == 1 else [r, x2], Y3)
                        if x2 == cv or x == c2v: continue        # c ~ c or c' ~ c' is impossible
                        w3.E.add(norm((cv, x2))); w3.E.add(norm((c2v, x)))
                        yield w3.facts()

def implied(case, child):
    kinds, Xp, E, NE = case
    ck, cXp, cE, cNE = child
    if tuple(ck) != tuple(kinds): return False
    if not same(kinds, Xp, cXp): return False
    return set(cE) <= E and set(cNE) <= NE

class Restricted(pickle.Unpickler):
    # certificates are data: refuse every global except plain containers
    def find_class(self, module, name):
        if module == 'builtins' and name in ('set', 'frozenset', 'tuple', 'list', 'dict'):
            return getattr(__import__('builtins'), name)
        raise pickle.UnpicklingError('forbidden global %s.%s' % (module, name))

def load_pickle(fn):
    # every committed pickle (certs*/, research-k3/out_*.pkl) is read through this
    with (gzip.open if fn.endswith('.gz') else open)(fn, 'rb') as f:
        return Restricted(f).load()

def verify(t, seen, stats, onpath=None):
    # seen: nodes fully verified; onpath: ancestors of t (a repeat there is a circular derivation)
    if onpath is None: onpath = set()
    if id(t) in onpath: raise Bad('circular certificate')
    if id(t) in seen: return
    w = t[1]; kinds, Xp, E, NE = w; k = len(kinds)
    E = set(E); NE = set(NE)
    if E & NE: raise Bad('contradictory world in certificate')
    X = tuple((i, 1) for i in range(k))
    def is_arr(a):
        return sorted(i for i, d in a) == list(range(k)) and all(d in (1, -1) for i, d in a)
    if not is_arr(Xp): raise Bad('X\' is not an arrangement')
    # closure: consecutive named vertices of X and X' are adjacent in every model
    E2 = set(E)
    for arr in (X, Xp):
        for s in range(k - 1):
            a, b = arr[s][0], arr[s + 1][0]
            if kinds[a] == 'v' and kinds[b] == 'v': E2.add(norm((a, b)))
    if t[0] == 'goal':
        cx, cxp = t[2], t[3]
        if not same(kinds, cx[0], X) or not same(kinds, cxp[0], Xp): raise Bad('chains do not start at X, X\'')
        if not same(kinds, cx[-1], cxp[-1]): raise Bad('chains do not meet')
        for ch in (cx, cxp):
            for p, q in zip(ch, ch[1:]):
                if not is_arr(q) or not legal_step(kinds, E2, tuple(p), tuple(q)): raise Bad('illegal step %s -> %s in %s' % (p, q, w))
        stats['goal'] += 1; stats['steps'] += len(cx) + len(cxp) - 2
        seen.add(id(t))
        return
    _, _, Y, c, c2, children = t
    if not is_arr(Y): raise Bad('Y is not an arrangement')
    if c != 'A' and kinds[c] != 'v': raise Bad('c is not a vertex')
    if c2 != 'B' and kinds[c2] != 'v': raise Bad('c2 is not a vertex')
    if c == 'A' and kinds[Y[0][0]] == 'v': c = Y[0][0]
    if c2 == 'B' and kinds[Y[-1][0]] == 'v': c2 = Y[-1][0]
    kids = [ch[1] for (_, ch) in children]
    ncase = 0
    for case in cases((kinds, Xp, E2, NE), Y, c, c2):
        ncase += 1
        if case[2] & case[3]: stats['contradictory'] += 1; continue
        if not any(implied(case, kw) for kw in kids):
            raise Bad('case not covered: world %s Y=%s c=%s c2=%s case=%s' % (w, Y, c, c2, case))
    stats['go'] += 1; stats['cases'] += ncase
    onpath.add(id(t))
    for (_, ch) in children: verify(ch, seen, stats, onpath)
    onpath.discard(id(t))
    seen.add(id(t))

if __name__ == '__main__':
    check_roots = '--roots' in sys.argv
    ORE = '--ore' in sys.argv
    cdir = 'certs_ore' if ORE else 'certs'
    files = sorted(glob.glob(cdir + '/class_*.pkl.gz'))
    stats = {'certificates': 0, 'go': 0, 'goal': 0, 'cases': 0, 'contradictory': 0, 'steps': 0}
    if check_roots:
        from gen_lemmas import classes, variants, build, Impossible
        cl = classes(); expected = {}
        for ci, cls in enumerate(cl):
            ws = set()
            for st in variants(cls):
                try: ws.add(build(*cls, st))
                except Impossible: pass
            expected[ci] = ws
        nexp = sum(len(v) for v in expected.values()); got = 0
    for fn in files:
        cls, store = Restricted(gzip.open(fn, 'rb')).load()
        ci = int(fn.split('_')[-1].split('.')[0])
        if check_roots:
            roots = {t[1] for t in store.values()}
            if roots != expected[ci]: raise Bad('roots of %s differ from the lemma list' % fn)
            got += len(roots)
        for st, t in store.items():
            verify(t, set(), stats); stats['certificates'] += 1
    print('files: %d' % len(files), stats)
    if check_roots: print('root worlds: %d verified = %d expected in total over %d classes (all classes present: %s)' % (got, nexp, len(cl), len(files) == len(cl)))
