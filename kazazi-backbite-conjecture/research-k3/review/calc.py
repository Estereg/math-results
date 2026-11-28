"""Own implementation, for this review, of the world calculus of proof/PROOF.md §6 (Lemma-1 splits) and of the
leaf rule of research-k3 (chains of valid arrangements at junction distance <= k).  Imports nothing from proof/
or research-k3/.

World format of the pickles: (kinds, Xp, E, NE): kinds[i] in {'v','s'} for the items of X in X order (all +),
Xp = tuple of (item, dir), E, NE = sets of pairs (a<b) of points.
"""
import itertools

def nrm(a, b): return (a, b) if a < b else (b, a)

def closure(kinds, Xp, E):
    """E plus pairs of consecutive points of X and of X' (true in every model)."""
    E2 = set(nrm(*e) for e in E); k = len(kinds)
    for arr in ([(i, 1) for i in range(k)], list(Xp)):
        for (a, _), (b, _) in zip(arr, arr[1:]):
            if kinds[a] == 'v' and kinds[b] == 'v': E2.add(nrm(a, b))
    return E2

def fix(kinds, arr): return tuple((i, d if kinds[i] == 's' else 1) for i, d in arr)
def rev(kinds, arr): return tuple((i, -d if kinds[i] == 's' else 1) for i, d in reversed(arr))
def same(kinds, a, b): return fix(kinds, a) == fix(kinds, b) or fix(kinds, a) == rev(kinds, b)
def is_arr(k, a): return sorted(i for i, _ in a) == list(range(k)) and all(d in (1, -1) for _, d in a)

# ------------------------------------------------------------------ refinement of a world (stable ids)
class Ref:
    def __init__(self, world=None):
        if world is None: return
        kinds, Xp, E, NE = world
        self.kind = {i: kinds[i] for i in range(len(kinds))}
        self.X = list(range(len(kinds)))
        self.Xp = [(i, d) for i, d in Xp]
        self.E = set(nrm(*e) for e in closure(kinds, Xp, E))
        self.NE = set(nrm(*e) for e in NE)
        self.nxt = len(kinds)
    def copy(self):
        o = Ref(); o.kind = dict(self.kind); o.X = list(self.X); o.Xp = list(self.Xp)
        o.E = set(self.E); o.NE = set(self.NE); o.nxt = self.nxt; return o
    def new(self, kd):
        i = self.nxt; self.nxt += 1; self.kind[i] = kd; return i
    def split(self, seg, Y, ydir_kinds):
        """split segment seg into new items given in the direction in which Y traverses seg.
        Returns (new Y, new ids in Y direction)."""
        assert self.kind[seg] == 's'
        d = dict(Y)[seg]
        ids = [self.new(kd) for kd in ydir_kinds]
        xdir = ids if d == 1 else ids[::-1]
        del self.kind[seg]
        p = self.X.index(seg); self.X[p:p + 1] = xdir
        def sub(arr):
            out = []
            for (i, dd) in arr:
                if i != seg: out.append((i, dd))
                else: out.extend((t, dd) for t in (xdir if dd == 1 else xdir[::-1]))
            return out
        self.Xp = sub(self.Xp)
        return sub(Y), ids
    def world(self):
        lab = {i: p for p, i in enumerate(self.X)}
        kinds = tuple(self.kind[i] for i in self.X)
        Xp = tuple((lab[i], d if self.kind[i] == 's' else 1) for i, d in self.Xp)
        E = {nrm(lab[a], lab[b]) for a, b in self.E}
        NE = {nrm(lab[a], lab[b]) for a, b in self.NE}
        E = closure(kinds, Xp, E)
        return kinds, Xp, frozenset(E), frozenset(NE)

def name_end(w, Y, first):
    """Name the first (last) vertex of Y. Yields (w, Y, vertex id)."""
    i, d = Y[0] if first else Y[-1]
    if w.kind[i] == 'v':
        yield w, Y, i; return
    w1 = w.copy(); w1.kind[i] = 'v'; yield w1, Y, i                   # the segment is one vertex
    w2 = w.copy()                                                      # >= 2 vertices: (a, rest) in Y direction
    Y2, ids = w2.split(i, Y, ['v', 's'] if first else ['s', 'v'])
    yield w2, Y2, (ids[0] if first else ids[1])

class SplitError(Exception): pass

def cases(world, Y, c, c2, ore=False):
    """All cases of Lemma 1 (Dirac: any c, c'; Ore: Lemma 1' -- c != c', plus the case c ~ c')
    applied to the ordering Y and vertices c, c' ('A' = first vertex of Y, 'B' = last vertex of Y)."""
    w0 = Ref(world); Y = list(Y)
    starts = [(w0, Y, c, c2)]
    if c == 'A':
        starts = [(w, Yv, x, cc2) for (ww, YY, _, cc2) in starts for (w, Yv, x) in name_end(ww, YY, True)]
    if c2 == 'B':
        starts = [(w, Yv, cc, x) for (ww, YY, cc, _) in starts for (w, Yv, x) in name_end(ww, YY, False)]
    for (w, Yl, cv, c2v) in starts:
        if w.kind[cv] != 'v' or w.kind[c2v] != 'v': raise SplitError('c, c\' must be points')
        if ore:
            if cv == c2v: raise SplitError('Ore: c = c\'')
            pr = nrm(cv, c2v)
            if pr in w.E: raise SplitError('Ore: c ~ c\' already known')
            if pr not in w.NE:
                w1 = w.copy(); w1.E.add(pr); yield w1.world()
                w = w.copy(); w.NE.add(pr)
        # (alpha) c ~ y_1
        for (wa, Ya, y1) in name_end(w, Yl, True):
            if y1 != cv:
                wa = wa.copy(); wa.E.add(nrm(cv, y1)); yield wa.world()
        # (beta) c' ~ y_N
        for (wb, Yb, yn) in name_end(w, Yl, False):
            if yn != c2v:
                wb = wb.copy(); wb.E.add(nrm(c2v, yn)); yield wb.world()
        # (gamma) not alpha, not beta, c ~ y_{i+1}, c' ~ y_i
        def finish(wg, Yg, x, x2):
            if x2 == cv or x == c2v: return None          # loops: impossible
            wg.E.add(nrm(cv, x2)); wg.E.add(nrm(c2v, x))
            f, l = Yg[0][0], Yg[-1][0]
            if wg.kind[f] == 'v' and f != cv: wg.NE.add(nrm(cv, f))       # not alpha
            if wg.kind[l] == 'v' and l != c2v: wg.NE.add(nrm(c2v, l))     # not beta
            return wg.world()
        for g in range(len(Yl)):
            i, d = Yl[g]
            if w.kind[i] == 's':                              # pair inside segment i: (L?, p, q, R?) in Y direction
                for hasL in (0, 1):
                    for hasR in (0, 1):
                        wg = w.copy()
                        Yg, ids = wg.split(i, Yl, ['s'] * hasL + ['v', 'v'] + ['s'] * hasR)
                        p, q = ids[hasL], ids[hasL + 1]
                        r = finish(wg, Yg, p, q)
                        if r: yield r
            if g + 1 < len(Yl):                               # pair = (last vertex of item g, first of item g+1)
                j = Yl[g + 1][0]
                lopts = ['pt'] if w.kind[i] == 'v' else ['one', 'more']
                ropts = ['pt'] if w.kind[j] == 'v' else ['one', 'more']
                for lo in lopts:
                    for ro in ropts:
                        wg = w.copy(); Yg = list(Yl)
                        if lo == 'pt': x = i
                        elif lo == 'one': wg.kind[i] = 'v'; x = i
                        else: Yg, ids = wg.split(i, Yg, ['s', 'v']); x = ids[1]
                        if ro == 'pt': x2 = j
                        elif ro == 'one': wg.kind[j] = 'v'; x2 = j
                        else: Yg, ids = wg.split(j, Yg, ['v', 's']); x2 = ids[0]
                        r = finish(wg, Yg, x, x2)
                        if r: yield r

def implied(case, child):
    """every model of case is a model of child"""
    k1, X1, E1, N1 = case; k2, X2, E2, N2 = child
    if tuple(k1) != tuple(k2) or not same(k1, X1, X2): return False
    return set(nrm(*e) for e in E2) <= set(E1) and set(nrm(*e) for e in N2) <= set(N1)

# ------------------------------------------------------------------ leaves
def ports(kinds, arr):
    out = []
    for i, d in arr:
        if kinds[i] == 'v': out.append((('p', i), ('p', i)))
        else: out.append(((('F', i), ('L', i)) if d == 1 else (('L', i), ('F', i))))
    return out

def junctions(kinds, arr):
    P = ports(kinds, arr)
    return {frozenset((a[1], b[0])) for a, b in zip(P, P[1:])}

def check_leaf(world, chain, k):
    """Returns the list of step sizes; raises on failure."""
    kinds, Xp, E, NE = world; n = len(kinds)
    X = tuple((i, 1) for i in range(n))
    known = {frozenset((('p', a), ('p', b))) for a, b in closure(kinds, Xp, E)} | junctions(kinds, X) | junctions(kinds, Xp)
    if not chain or not same(kinds, chain[0], X) or not same(kinds, chain[-1], Xp): raise SplitError('chain ends')
    Js = []
    for z in chain:
        if not is_arr(n, z): raise SplitError('not an arrangement')
        J = junctions(kinds, z)
        if not J <= known: raise SplitError('unknown junction')
        Js.append(J)
    steps = [len(a - b) for a, b in zip(Js, Js[1:])]
    if any(s > k for s in steps): raise SplitError('step > %d' % k)
    return steps
