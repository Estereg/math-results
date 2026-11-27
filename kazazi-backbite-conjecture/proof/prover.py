#!/usr/bin/env python3
"""Symbolic block-level prover for statements of the form
   "in a graph where every Hamiltonian path with non-adjacent ends has an Ore crossing
    (e.g. min degree >= n/2), the Hamiltonian paths X and X' are backbite-equivalent".

A world = a Hamiltonian path X written as a sequence of items; an item is a named vertex ('v')
or a segment ('s') = a nonempty run of consecutive path vertices of unknown length, unnamed.
Known edges / non-edges are between named vertices.  X' is a rearrangement of the items (segments
may be reversed).  Sound moves:
  * backbite from a named end a to a named vertex y with a~y known (cuts the junction before y);
  * rotation: if both ends are named and known adjacent, cut the cycle at any junction instead.
Case splits (AND nodes):
  * Ore on a reachable path Y with ends a,b: either a~b, or there are consecutive x,x' on Y with
    a~x', b~x.  The pair (x,x') is a junction between items or lies inside a segment; unnamed
    vertices get named by splitting segments (all emptiness sub-cases enumerated).
"""
import sys
from itertools import product

sys.setrecursionlimit(10000)

class B:
    """mutable builder"""
    def __init__(self, kinds, X, Xp, E, NE):
        self.kinds = dict(kinds); self.X = list(X); self.Xp = list(Xp)
        self.E = set(E); self.NE = set(NE); self.next = max(self.kinds) + 1 if self.kinds else 0
    def copy(self):
        b = B(self.kinds, self.X, self.Xp, self.E, self.NE); b.next = self.next; return b
    def new(self, kind):
        i = self.next; self.next += 1; self.kinds[i] = kind; return i
    def replace(self, seg, plus_items, paths=()):
        """replace segment `seg` by the list of ids plus_items (in + orientation). Updates X, Xp and the given extra paths (lists of (id,dir)), returns the updated extra paths."""
        del self.kinds[seg]
        def sub(path):
            out = []
            for (i, d) in path:
                if i != seg: out.append((i, d))
                elif d == 1: out.extend((j, 1) for j in plus_items)
                else: out.extend((j, -1) for j in reversed(plus_items))
            return out
        self.X = sub(self.X); self.Xp = sub(self.Xp)
        return [sub(p) for p in paths]
    def add_edge(self, a, b):
        e = (a, b) if a < b else (b, a)
        if e in self.NE: return False
        self.E.add(e); return True
    def add_nonedge(self, a, b):
        e = (a, b) if a < b else (b, a)
        if e in self.E: return False
        self.NE.add(e); return True
    def canon(self):
        lab = {}
        for pos, (i, d) in enumerate(self.X):
            assert d == 1
            lab[i] = pos
        kinds = tuple(self.kinds[i] for (i, d) in self.X)
        Xp = tuple((lab[i], d if self.kinds[i] == 's' else 1) for (i, d) in self.Xp)
        E = set((min(lab[a], lab[b]), max(lab[a], lab[b])) for (a, b) in self.E)
        NE = set((min(lab[a], lab[b]), max(lab[a], lab[b])) for (a, b) in self.NE)
        k = len(kinds)
        for p in range(k - 1):
            if kinds[p] == 'v' and kinds[p + 1] == 'v': E.add((p, p + 1))
        for p in range(k - 1):
            (i, _), (j, _) = Xp[p], Xp[p + 1]
            if kinds[i] == 'v' and kinds[j] == 'v': E.add((min(i, j), max(i, j)))
        if E & NE: return None
        # choose canonical orientation of Xp
        r = rev(Xp)
        if r < Xp: Xp = r
        return (kinds, Xp, frozenset(E), frozenset(NE)), lab

def rev(path):
    return tuple((i, -d) for (i, d) in reversed(path))

def fix(kinds, path):
    """normalise direction of named vertices to +1"""
    return tuple((i, d if kinds[i] == 's' else 1) for (i, d) in path)

def cpath(path):
    r = rev_k(path)
    return path if path <= r else r

KINDS = None
def rev_k(path):
    return tuple((i, (-d if KINDS[i] == 's' else 1)) for (i, d) in reversed(path))

def neighbours(kinds, E, path):
    """block-level moves. yields (newpath, description)"""
    k = len(path)
    def adj(a, b): return ((a, b) if a < b else (b, a)) in E
    def rv(seg): return tuple((i, (-d if kinds[i] == 's' else 1)) for (i, d) in reversed(seg))
    a, b = path[0][0], path[-1][0]
    av, bv = kinds[a] == 'v', kinds[b] == 'v'
    if av:
        for j in range(2, k):
            y = path[j][0]
            if kinds[y] == 'v' and adj(a, y):
                yield rv(path[:j]) + path[j:], ('bb', a, y)
    if bv:
        for j in range(0, k - 2):
            y = path[j][0]
            if kinds[y] == 'v' and adj(b, y):
                yield path[:j + 1] + rv(path[j + 1:]), ('bb', b, y)
    if av and bv and adj(a, b):
        for j in range(1, k):
            yield path[j:] + path[:j], ('rot', path[j - 1][0], path[j][0])

NORMALIZE = False   # True: forget the (meaningless) direction of named vertices before searching.  Left False for the
                    # stored Dirac certificates (reproducibility); with False the search is merely less complete.

def reach(world, start, cap=4000):
    global KINDS
    kinds, Xp, E, NE = world
    KINDS = kinds
    if NORMALIZE: start = tuple((i, d if kinds[i] == 's' else 1) for (i, d) in start)
    s = cpath(start)
    par = {s: None}
    q = [s]; h = 0
    while h < len(q) and len(par) < cap:
        p = q[h]; h += 1
        for np_, desc in neighbours(kinds, E, p):
            c = cpath(np_)
            if c not in par:
                par[c] = (p, desc); q.append(c)
    return par

def goal(world, cap=4000):
    kinds, Xp, E, NE = world
    X = tuple((i, 1) for i in range(len(kinds)))
    r1 = reach(world, X, cap)
    if NORMALIZE: Xp = tuple((i, d if kinds[i] == 's' else 1) for (i, d) in Xp)
    c = cpath(Xp)
    if c in r1: return True, r1, None
    r2 = reach(world, Xp, cap)
    common = set(r1) & set(r2)
    return (len(common) > 0), r1, r2

def ore_children(world, Y):
    """Y: path (tuple of (label,dir)) of the world. Returns list of (description, childworld) or None if Y useless.
       Children whose assumptions contradict known facts are dropped."""
    kinds, Xp, E, NE = world
    k = len(kinds)
    base = B({i: kinds[i] for i in range(k)}, [(i, 1) for i in range(k)], list(Xp), E, NE)
    Y = list(Y)
    out = []
    # step 1: peel ends
    def end_cases(b, Yl, left):
        idx = 0 if left else len(Yl) - 1
        (i, d) = Yl[idx]
        if b.kinds[i] == 'v':
            return [(b, Yl, i, '')]
        res = []
        # single
        b1 = b.copy(); b1.kinds[i] = 'v'; Y1 = list(Yl); Y1[idx] = (i, 1)
        res.append((b1, Y1, i, ('L' if left else 'R') + 'end-single '))
        # long
        b2 = b.copy(); e = b2.new('v'); r = b2.new('s')
        # Y-orientation: left: (e, r); right: (r, e)
        yor = [e, r] if left else [r, e]
        plus = yor if d == 1 else list(reversed(yor))
        (Y2,) = b2.replace(i, plus, [Yl])
        res.append((b2, Y2, e, ('L' if left else 'R') + 'end-long '))
        return res
    for (b1, Y1, a, da) in end_cases(base, Y, True):
        for (b2, Y2, bb_, db) in end_cases(b1, Y1, False):
            pre = da + db
            e_ab = (a, bb_) if a < bb_ else (bb_, a)
            if e_ab in b2.E:
                if pre == '': return None  # closable path with named ends: no Ore information
                c = b2.canon()
                if c: out.append((pre + 'ends-known-adjacent', c[0]))
                continue
            # adjacent case
            if e_ab not in b2.NE:
                b3 = b2.copy(); b3.add_edge(a, bb_)
                c = b3.canon()
                if c: out.append((pre + 'ends-adjacent', c[0]))
            b2 = b2.copy()
            if not b2.add_nonedge(a, bb_): continue
            n = len(Y2)
            # gaps
            for g in range(1, n):
                (iL, dL), (iR, dR) = Y2[g - 1], Y2[g]
                Lopts = ['v'] if b2.kinds[iL] == 'v' else ['single', 'long']
                Ropts = ['v'] if b2.kinds[iR] == 'v' else ['single', 'long']
                for lo, ro in product(Lopts, Ropts):
                    b3 = b2.copy()
                    if lo == 'v': x = iL
                    elif lo == 'single': b3.kinds[iL] = 'v'; x = iL
                    else:
                        x = b3.new('v'); r = b3.new('s')
                        yor = [r, x]
                        b3.replace(iL, yor if dL == 1 else [x, r])
                    if ro == 'v': x2 = iR
                    elif ro == 'single': b3.kinds[iR] = 'v'; x2 = iR
                    else:
                        x2 = b3.new('v'); r = b3.new('s')
                        b3.replace(iR, [x2, r] if dR == 1 else [r, x2])
                    if x == a or x2 == bb_: continue
                    if not b3.add_edge(a, x2): continue
                    if not b3.add_edge(bb_, x): continue
                    c = b3.canon()
                    if c: out.append((pre + 'cross gap%d %s/%s' % (g, lo, ro), c[0]))
            # interiors
            for g in range(n):
                (i, d) = Y2[g]
                if b2.kinds[i] != 's': continue
                for le, re_ in product([0, 1], [0, 1]):
                    b3 = b2.copy()
                    p = b3.new('v'); q = b3.new('v')
                    yor = []
                    if le: yor.append(b3.new('s'))
                    yor += [p, q]
                    if re_: yor.append(b3.new('s'))
                    b3.replace(i, yor if d == 1 else list(reversed(yor)))
                    if not b3.add_edge(a, q): continue
                    if not b3.add_edge(bb_, p): continue
                    c = b3.canon()
                    if c: out.append((pre + 'cross inside item%d L%d R%d' % (g, le, re_), c[0]))
    # dedupe
    seen = set(); res = []
    for d, w in out:
        if w not in seen:
            seen.add(w); res.append((d, w))
    return res

class Prover:
    def __init__(self, cap=3000, verbose=False, maxitems=40):
        self.memo = {}       # world -> max depth proven (int) / proof
        self.fail = {}       # world -> max depth failed
        self.proofs = {}
        self.cap = cap; self.nodes = 0; self.verbose = verbose; self.maxitems = maxitems
        self.goalcache = {}
    def goal(self, w):
        g = self.goalcache.get(w)
        if g is None:
            ok, r1, r2 = goal(w, self.cap)
            cands = None
            if not ok:
                cands = list(r1.keys()) + [p for p in r2.keys() if p not in r1]
            g = (ok, cands)
            self.goalcache[w] = g
        return g
    def prove(self, w, depth):
        if w in self.proofs: return True
        if self.fail.get(w, -1) >= depth: return False
        self.nodes += 1
        ok, cands = self.goal(w)
        if ok:
            self.proofs[w] = ('goal',); return True
        if depth == 0 or len(w[0]) > self.maxitems:
            self.fail[w] = max(self.fail.get(w, -1), depth); return False
        kinds, Xp, E, NE = w
        scored = []
        for Y in cands:
            ch = ore_children(w, Y)
            if not ch: continue
            un = [c for c in ch if not (c[1] in self.proofs or self.goal(c[1])[0])]
            for c in ch:
                if c[1] not in self.proofs and self.goal(c[1])[0]: self.proofs[c[1]] = ('goal',)
            if not un:
                self.proofs[w] = ('ore', Y, ch); return True
            scored.append((len(un), len(ch), Y, ch, un))
        if depth == 1:
            self.fail[w] = max(self.fail.get(w, -1), depth); return False
        scored.sort(key=lambda t: (t[0], t[1]))
        for (nu, nc, Y, ch, un) in scored:
            # skip quickly if some unresolved child is known to fail at depth-1
            if any(self.fail.get(c[1], -1) >= depth - 1 for c in un): continue
            good = True
            for c in un:
                if not self.prove(c[1], depth - 1): good = False; break
            if good:
                self.proofs[w] = ('ore', Y, ch); return True
        self.fail[w] = max(self.fail.get(w, -1), depth); return False

def make_world(items, Xp, edges=(), nonedges=()):
    """items: list of (name, kind) in X order; Xp: list of names, prefix '-' for reversed segment; edges/nonedges: pairs of names"""
    idx = {nm: i for i, (nm, kd) in enumerate(items)}
    kinds = {i: kd for i, (nm, kd) in enumerate(items)}
    xp = []
    for nm in Xp:
        d = 1
        if nm.startswith('-'): nm = nm[1:]; d = -1
        xp.append((idx[nm], d))
    E = set(); NE = set()
    for a, b in edges: E.add((min(idx[a], idx[b]), max(idx[a], idx[b])))
    for a, b in nonedges: NE.add((min(idx[a], idx[b]), max(idx[a], idx[b])))
    b = B(kinds, [(i, 1) for i in range(len(items))], xp, E, NE)
    c = b.canon()
    return c[0] if c else None

def show(w):
    kinds, Xp, E, NE = w
    def nm(i): return ('v%d' if kinds[i] == 'v' else 'S%d') % i
    s = 'X=(' + ' '.join(nm(i) for i in range(len(kinds))) + ')  X\'=(' + ' '.join(('-' if d < 0 else '') + nm(i) for i, d in Xp) + ')'
    s += '  E=' + ','.join('%d~%d' % e for e in sorted(E)) + ('  NE=' + ','.join('%d|%d' % e for e in sorted(NE)) if NE else '')
    return s

def expand(specs):
    """specs: list of worlds-or-None"""
    return [w for w in specs if w is not None]

def opt_variants(items):
    """items: list of (name, kind) where kind may be 's?' meaning optional segment. yields concrete item lists and set of dropped names"""
    optional = [i for i, (nm, kd) in enumerate(items) if kd == 's?']
    for mask in product([0, 1], repeat=len(optional)):
        drop = {items[i][0] for i, m in zip(optional, mask) if not m}
        yield [(nm, 's' if kd == 's?' else kd) for (nm, kd) in items if nm not in drop], drop

def run_lemma(name, items, Xp, edges=(), nonedges=(), maxdepth=3, cap=3000, verbose=True):
    allok = True; res = []
    for its, drop in opt_variants(items):
        xp = [nm for nm in Xp if nm.lstrip('-') not in drop]
        w = make_world(its, xp, edges, nonedges)
        if w is None:
            continue
        P = Prover(cap=cap)
        got = None
        for d in range(0, maxdepth + 1):
            if P.prove(w, d): got = d; break
        res.append((drop, got, P.nodes))
        if verbose: print('  %s: drop=%s -> depth %s (nodes %d)' % (name, sorted(drop), got, P.nodes)); sys.stdout.flush()
        if got is None: allok = False
    return allok, res

if __name__ == '__main__':
    md = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    # AT: adjacent transposition (A a v w b B) -> (A a w v b B), a~w, v~b
    print('AT')
    run_lemma('AT', [('A', 's?'), ('a', 'v'), ('v', 'v'), ('w', 'v'), ('b', 'v'), ('B', 's?')],
              ['A', 'a', 'w', 'v', 'b', 'B'], [('a', 'w'), ('v', 'b')], maxdepth=md)
    # ISR3
    print('ISR |M|=3')
    run_lemma('ISR3', [('A', 's?'), ('a', 'v'), ('x', 'v'), ('y', 'v'), ('z', 'v'), ('b', 'v'), ('B', 's?')],
              ['A', 'a', 'z', 'y', 'x', 'b', 'B'], [('a', 'z'), ('x', 'b')], maxdepth=md)
    print('ISR general')
    run_lemma('ISR', [('A', 's?'), ('a', 'v'), ('x', 'v'), ('M', 's'), ('z', 'v'), ('b', 'v'), ('B', 's?')],
              ['A', 'a', 'z', '-M', 'x', 'b', 'B'], [('a', 'z'), ('x', 'b')], maxdepth=md)
