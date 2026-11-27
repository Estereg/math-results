#!/usr/bin/env python3
"""Symbolic prover, version 2: uses the generalized crossing rule (GO).

(GO)  Let G have min degree >= n/2 (more generally d(c)+d(c') >= n for the two vertices used), let
      Y = (y_1,...,y_n) be ANY ordering of V(G) (we use Hamiltonian paths) and c, c' any vertices (c = c' allowed).
      Then  c ~ y_1,  or  c' ~ y_n,  or there is i in [1,n-1] with c ~ y_{i+1} and c' ~ y_i.
      Proof: I = {i in [1,n-1] : c ~ y_{i+1}} has d(c) - [c~y_1] elements, I' = {i in [1,n-1] : c' ~ y_i} has
      d(c') - [c'~y_n] elements; if c !~ y_1 and c' !~ y_n then |I|+|I'| >= n > n-1.
World model and moves as in prover.py.
"""
import sys
from itertools import product
from prover import B, rev, reach, goal, make_world, show, opt_variants
import prover

def go_children(world, Y, ci, c2i, ore=False):
    """Y: tuple of (label,dir).  ci / c2i: label of a named vertex, or 'A' (first vertex of Y) / 'B' (last vertex of Y).
    Returns list of (desc, childworld), or None if the application is useless (some case gives no information).
    ore=True: the rule for graphs that only satisfy Ore's condition d(x)+d(y) >= n for NON-ADJACENT x != y:
    c and c' must be distinct; if they are not known to be non-adjacent there is the extra case "c ~ c'",
    and Lemma 1 is applied in the remaining case c !~ c'."""
    kinds, Xp, E, NE = world
    k = len(kinds)
    base = B({i: kinds[i] for i in range(k)}, [(i, 1) for i in range(k)], list(Xp), E, NE)
    out = []
    parent = world

    def end_cases(b, Yl, left):
        idx = 0 if left else len(Yl) - 1
        (i, d) = Yl[idx]
        if b.kinds[i] == 'v':
            return [(b, Yl, i, '')]
        res = []
        b1 = b.copy(); b1.kinds[i] = 'v'; Y1 = list(Yl); Y1[idx] = (i, 1)
        res.append((b1, Y1, i, ('L' if left else 'R') + 'end-single '))
        b2 = b.copy(); e = b2.new('v'); r = b2.new('s')
        yor = [e, r] if left else [r, e]
        plus = yor if d == 1 else list(reversed(yor))
        (Y2,) = b2.replace(i, plus, [Yl])
        res.append((b2, Y2, e, ('L' if left else 'R') + 'end-long '))
        return res

    starts = [(base, list(Y), None, None, '')]
    if ci == 'A':
        starts = [(b, Yl, a, None, d) for (b0, Y0, _, _, d0) in starts for (b, Yl, a, d) in end_cases(b0, Y0, True)]
    else:
        starts = [(b, Yl, ci, None, d) for (b, Yl, _, _, d) in starts]
    if c2i == 'B':
        starts = [(b, Yl, c, bb_, d0 + d) for (b0, Y0, c, _, d0) in starts for (b, Yl, bb_, d) in end_cases(b0, Y0, False)]
    else:
        starts = [(b, Yl, c, c2i, d) for (b, Yl, c, _, d) in starts]

    def emit(desc, b):
        cn = b.canon()
        if cn is None: return True
        if cn[0] == parent: return False      # no information: useless application
        out.append((desc, cn[0])); return True

    for (b0, Y0, c, c2, pre) in starts:
        if ore:
            if c == c2: return None
            cn0 = b0.canon()
            if cn0 is None: continue
            lab0 = cn0[1]; e0 = (min(lab0[c], lab0[c2]), max(lab0[c], lab0[c2]))
            if e0 in cn0[0][2]: return None           # c ~ c' known: Ore's condition says nothing
            if e0 not in cn0[0][3]:
                bb = b0.copy(); bb.add_edge(c, c2)
                if not emit(pre + "c~c'", bb): return None
                b0 = b0.copy(); b0.add_nonedge(c, c2)
        n = len(Y0)
        def known(bb, p, q):
            return ((p, q) if p < q else (q, p)) in bb.E
        # case alpha: c ~ first vertex
        (i0, d0) = Y0[0]
        if b0.kinds[i0] == 'v':
            if i0 != c:
                bb = b0.copy()
                if bb.add_edge(c, i0):
                    if not emit(pre + 'c~first', bb): return None
        else:
            bb = b0.copy(); bb.kinds[i0] = 'v'
            if bb.add_edge(c, i0):
                if not emit(pre + 'c~first(single)', bb): return None
            bb = b0.copy(); e = bb.new('v'); r = bb.new('s')
            bb.replace(i0, [e, r] if d0 == 1 else [r, e])
            bb.add_edge(c, e)
            if not emit(pre + 'c~first(long)', bb): return None
        # case beta: c' ~ last vertex
        (i1, d1) = Y0[-1]
        if b0.kinds[i1] == 'v':
            if i1 != c2:
                bb = b0.copy()
                if bb.add_edge(c2, i1):
                    if not emit(pre + "c'~last", bb): return None
        else:
            bb = b0.copy(); bb.kinds[i1] = 'v'
            if bb.add_edge(c2, i1):
                if not emit(pre + "c'~last(single)", bb): return None
            bb = b0.copy(); e = bb.new('v'); r = bb.new('s')
            bb.replace(i1, [r, e] if d1 == 1 else [e, r])
            bb.add_edge(c2, e)
            if not emit(pre + "c'~last(long)", bb): return None
        # gamma cases; record the non-edges of alpha/beta when the end is named
        b2 = b0.copy()
        if b2.kinds[i0] == 'v' and i0 != c:
            if not b2.add_nonedge(c, i0): continue      # c ~ first known: all remaining cases are covered by alpha... (alpha was trivial -> returned None already)
        if b2.kinds[i1] == 'v' and i1 != c2:
            if not b2.add_nonedge(c2, i1): continue
        for g in range(1, n):
            (iL, dL), (iR, dR) = Y0[g - 1], Y0[g]
            Lopts = ['v'] if b2.kinds[iL] == 'v' else ['single', 'long']
            Ropts = ['v'] if b2.kinds[iR] == 'v' else ['single', 'long']
            for lo, ro in product(Lopts, Ropts):
                b3 = b2.copy()
                if lo == 'v': x = iL
                elif lo == 'single': b3.kinds[iL] = 'v'; x = iL
                else:
                    x = b3.new('v'); r = b3.new('s')
                    b3.replace(iL, [r, x] if dL == 1 else [x, r])
                if ro == 'v': x2 = iR
                elif ro == 'single': b3.kinds[iR] = 'v'; x2 = iR
                else:
                    x2 = b3.new('v'); r = b3.new('s')
                    b3.replace(iR, [x2, r] if dR == 1 else [r, x2])
                if x2 == c or x == c2: continue
                if not b3.add_edge(c, x2): continue
                if not b3.add_edge(c2, x): continue
                if not emit(pre + 'cross gap%d %s/%s' % (g, lo, ro), b3): return None
        for g in range(n):
            (i, d) = Y0[g]
            if b2.kinds[i] != 's': continue
            for le, re_ in product([0, 1], [0, 1]):
                b3 = b2.copy()
                p = b3.new('v'); q = b3.new('v')
                yor = []
                if le: yor.append(b3.new('s'))
                yor += [p, q]
                if re_: yor.append(b3.new('s'))
                b3.replace(i, yor if d == 1 else list(reversed(yor)))
                if not b3.add_edge(c, q): continue
                if not b3.add_edge(c2, p): continue
                if not emit(pre + 'cross inside item%d L%d R%d' % (g, le, re_), b3): return None
    seen = set(); res = []
    for d, w in out:
        if w not in seen:
            seen.add(w); res.append((d, w))
    return res

class Prover2:
    def __init__(self, cap=600, ycap=40, maxitems=30, maxunres=3, ore=False):
        self.ore = ore
        self.proofs = {}; self.fail = {}; self.goalcache = {}
        self.cap = cap; self.ycap = ycap; self.maxitems = maxitems; self.nodes = 0; self.maxunres = maxunres
        self.ntests = 0
    def goal(self, w):
        g = self.goalcache.get(w)
        if g is None:
            self.ntests += 1
            ok, r1, r2 = goal(w, self.cap)
            cands = None
            if not ok:
                # order candidates by BFS distance: X, X' first
                l1 = list(r1.keys()); l2 = [p for p in r2.keys() if p not in r1]
                cands = []
                for i in range(max(len(l1), len(l2))):
                    if i < len(l1): cands.append(l1[i])
                    if i < len(l2): cands.append(l2[i])
            g = (ok, cands)
            self.goalcache[w] = g
        return g
    def solved0(self, w):
        if w in self.proofs: return True
        if self.goal(w)[0]:
            self.proofs[w] = ('goal',); return True
        return False
    def candidates(self, w, cands):
        kinds = w[0]
        named = [i for i in range(len(kinds)) if kinds[i] == 'v']
        for Y in cands[:self.ycap]:
            cs = list(named) + ([] if kinds[Y[0][0]] == 'v' else ['A'])
            c2s = list(named) + ([] if kinds[Y[-1][0]] == 'v' else ['B'])
            # classical Ore first
            first = (Y[0][0] if kinds[Y[0][0]] == 'v' else 'A', Y[-1][0] if kinds[Y[-1][0]] == 'v' else 'B')
            yield (Y, first[0], first[1])
            for c in cs:
                for c2 in c2s:
                    if (c, c2) != first: yield (Y, c, c2)
    def prove(self, w, depth):
        if w in self.proofs: return True
        if self.fail.get(w, -1) >= depth: return False
        self.nodes += 1
        ok, cands = self.goal(w)
        if ok:
            self.proofs[w] = ('goal',); return True
        if depth == 0 or len(w[0]) > self.maxitems:
            self.fail[w] = max(self.fail.get(w, -1), depth); return False
        scored = []
        for (Y, c, c2) in self.candidates(w, cands):
            ch = go_children(w, Y, c, c2, self.ore)
            if not ch: continue
            un = []
            bad = False
            for cw in ch:
                if not self.solved0(cw[1]):
                    un.append(cw)
                    if depth == 1 or len(un) > self.maxunres: bad = True; break
            if bad: continue
            if not un:
                self.proofs[w] = ('go', Y, c, c2, ch); return True
            scored.append((len(un), len(ch), Y, c, c2, ch, un))
        if depth == 1:
            self.fail[w] = max(self.fail.get(w, -1), depth); return False
        scored.sort(key=lambda t: (t[0], t[1]))
        for (nu, nc, Y, c, c2, ch, un) in scored:
            if any(self.fail.get(cw[1], -1) >= depth - 1 for cw in un): continue
            good = True
            for cw in un:
                if not self.prove(cw[1], depth - 1): good = False; break
            if good:
                self.proofs[w] = ('go', Y, c, c2, ch); return True
        self.fail[w] = max(self.fail.get(w, -1), depth); return False

def run_lemma(name, items, Xp, edges=(), nonedges=(), maxdepth=2, verbose=True, **kw):
    import time
    allok = True; res = []
    for its, drop in opt_variants(items):
        xp = [nm for nm in Xp if nm.lstrip('-') not in drop]
        w = make_world(its, xp, edges, nonedges)
        if w is None: continue
        P = Prover2(**kw)
        got = None; t = time.time()
        for d in range(0, maxdepth + 1):
            if P.prove(w, d): got = d; break
        res.append((drop, got, P))
        if verbose: print('  %s: drop=%s -> depth %s (nodes %d, goal tests %d, %.1fs)' % (name, sorted(drop), got, P.nodes, P.ntests, time.time() - t)); sys.stdout.flush()
        if got is None: allok = False
    return allok, res

if __name__ == '__main__':
    md = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    print('ISR general')
    run_lemma('ISR', [('A', 's?'), ('a', 'v'), ('x', 'v'), ('M', 's'), ('z', 'v'), ('b', 'v'), ('B', 's?')],
              ['A', 'a', 'z', '-M', 'x', 'b', 'B'], [('a', 'z'), ('x', 'b')], maxdepth=md)
