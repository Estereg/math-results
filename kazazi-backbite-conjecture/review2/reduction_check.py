#!/usr/bin/env python3
"""Second referee: independent mechanical check of the reduction of PROOF.md section 5.

Written from the definitions of PROOF.md sections 2-3 only.  It does not import gen_lemmas.py,
prover*.py, verify.py or any referee code.  The certificate pickles are read with a restricted
unpickler (no globals except builtin containers), and only their ROOT worlds are used.

For every abstract configuration (n, m, j, c1, c2), 3 <= n <= NMAX:
    P = (1, ..., n), u = m, v = m+1, move target j (2 <= j <= n, j != m+1),
    c1 an exit index of P, c2 an exit index of P' = (j-1, ..., 1, j, ..., n) in the written
    orientation, with the roles of u and v exchanged when v precedes u in P',
the script
  1. collects the hypotheses that the configuration gives (edges of P other than uv, the move
     edge {1, j}, the exit conditions of c1 and c2, the non-edge uv);
     configurations whose hypotheses contain a loop or the pair uv are impossible in every
     simple graph and are skipped;
  2. computes X = E_c1(P) and X' = E_c2(P') at the level of vertices;
  3. names exactly the vertices occurring in a hypothesis (and u, v) and replaces every
     maximal run of unnamed consecutive vertices of P by a segment; it ASSERTS that every
     segment is a run (forward or backward) of X and of X';
  4. checks that some certified root world R has the same items and the same X' (up to
     reversal, signs of points ignored), with E(R) contained in the known edges and
     NE(R) contained in the known non-edges of the configuration.
Then every concrete configuration (F, u, v, P, j, c1, c2) with these positions is a model of R.

Why NMAX = 17 suffices: shrinking a segment of length >= 2 to length 1 changes neither the
named vertices nor any hypothesis nor the item sequences of X and X', so the world of a
configuration equals the world of the configuration in which every segment has length 1.
That configuration has (#named) + (#segments) <= 8 + 9 = 17 vertices (named vertices separate
segments).  (In fact <= 15, see REVIEW.md; we run to 17 to avoid relying on that.)
"""
import sys, os, gzip, pickle, io, glob
from collections import defaultdict


class Restricted(pickle.Unpickler):
    def find_class(self, module, name):
        if module == 'builtins' and name in ('set', 'frozenset', 'tuple', 'list', 'dict'):
            return getattr(__import__('builtins'), name)
        raise pickle.UnpicklingError('forbidden global %s.%s' % (module, name))


def pr(a, b):
    return (a, b) if a < b else (b, a)


def load_roots(cdir):
    roots = defaultdict(list)
    count = 0
    for fn in sorted(glob.glob(os.path.join(cdir, 'class_*.pkl.gz'))):
        cls, store = Restricted(io.BytesIO(gzip.open(fn, 'rb').read())).load()
        for st, t in store.items():
            kinds, Xp, E, NE = t[1]
            kinds = tuple(kinds)
            xp = tuple((i, d if kinds[i] == 's' else 1) for (i, d) in Xp)
            rxp = tuple((i, -d if kinds[i] == 's' else 1) for (i, d) in reversed(xp))
            key = (kinds, min(xp, rxp))
            roots[key].append((frozenset(pr(*e) for e in E), frozenset(pr(*e) for e in NE), (fn, st)))
            count += 1
    return roots, count


def flip(block):
    """reverse a block of signed vertices (x, s); the sign records the direction of traversal."""
    return tuple((x, -s) for (x, s) in reversed(block))


def exit_path(seq, um, c):
    """seq: tuple of vertices (1-based positions 1..n in the formulas), um: index (1-based) with
    seq[um-1] = 'u-role', seq[um] = 'v-role'.  Returns (hypotheses, exit path) or None if c = um."""
    n = len(seq)
    p = lambda i: seq[i - 1][0]
    uu, vv = p(um), p(um + 1)
    if c == um:
        return None
    hyp = []
    if c < um:
        hyp.append((vv, p(c + 1)))
        if c > 0:
            hyp.append((uu, p(c)))
        E = seq[:c] + flip(seq[c:um]) + seq[um:]
    else:
        hyp.append((uu, p(c)))
        if c < n:
            hyp.append((vv, p(c + 1)))
        E = seq[:um] + flip(seq[um:c]) + seq[c:]
    return hyp, E


def world_of(n, m, j, c1, c2):
    P = tuple((x, 1) for x in range(1, n + 1))
    u, v = m, m + 1
    Pp = flip(P[:j - 1]) + P[j - 1:]
    # position of the pair {u, v} in P'
    pos = {x: i + 1 for i, (x, s) in enumerate(Pp)}
    mp = min(pos[u], pos[v])
    assert abs(pos[u] - pos[v]) == 1
    r1 = exit_path(P, m, c1)
    r2 = exit_path(Pp, mp, c2)
    if r1 is None or r2 is None:
        return None
    hyp = [(1, j)] + r1[0] + r2[0]
    X, Xq = r1[1], r2[1]
    for (a, b) in hyp:
        if a == b or pr(a, b) == pr(u, v):
            return 'impossible'
    named = {u, v}
    for (a, b) in hyp:
        named.add(a); named.add(b)
    # items: points and maximal unnamed runs of P
    items = []          # list of tuples of vertices in P order
    run = []
    for (x, _) in P:
        if x in named:
            if run:
                items.append(tuple(run)); run = []
            items.append((x,))
        else:
            run.append(x)
    if run:
        items.append(tuple(run))
    kind = ['v' if (len(it) == 1 and it[0] in named) else 's' for it in items]
    item_of = {}
    for k, it in enumerate(items):
        for x in it:
            item_of[x] = k

    def as_items(seq):
        out = []
        t = 0
        while t < len(seq):
            k = item_of[seq[t][0]]
            it = items[k]
            L = len(it)
            blk = seq[t:t + L]
            if blk == tuple((x, 1) for x in it):
                d = 1
            elif blk == tuple((x, -1) for x in reversed(it)):
                d = -1
            else:
                raise AssertionError('segment %s is not a run of %s' % (it, seq))
            if kind[k] == 'v':
                d = 1
            out.append((k, d))
            t += L
        return out

    Xi = as_items(X)
    Xqi = as_items(Xq)
    # relabel by position in X and orient every segment as in X
    lab = {k: t for t, (k, d) in enumerate(Xi)}
    dirX = {k: d for (k, d) in Xi}
    kinds = tuple(kind[k] for (k, d) in Xi)
    xp = tuple((lab[k], d * dirX[k] if kind[k] == 's' else 1) for (k, d) in Xqi)
    rxp = tuple((i, -d if kinds[i] == 's' else 1) for (i, d) in reversed(xp))
    # known edges: hypotheses, edges of P other than uv, consecutive points of X and X'
    pt = lambda x: lab[item_of[x]]
    K = set(pr(pt(a), pt(b)) for (a, b) in hyp)
    for seq, allowed in ((P, False), (X, True), (Xq, True)):
        seq = [x for (x, _) in seq]
        for a, b in zip(seq, seq[1:]):
            if a in named and b in named and (allowed or pr(a, b) != pr(u, v)):
                K.add(pr(pt(a), pt(b)))
    NEk = {pr(pt(u), pt(v))}
    assert not (K & NEk), 'X or X\' would use uv'
    return (kinds, min(xp, rxp)), K, NEk


def main():
    cdir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), '..', 'proof', 'certs')
    NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 17
    roots, nroots = load_roots(cdir)
    print('certified roots read:', nroots, 'distinct (items, X\') keys:', len(roots))
    hit = set()
    tot = imp = 0
    maxitems = 0
    for n in range(3, NMAX + 1):
        cn = 0
        for m in range(1, n):
            for j in range(2, n + 1):
                if j == m + 1:
                    continue
                for c1 in range(0, n + 1):
                    for c2 in range(0, n + 1):
                        r = world_of(n, m, j, c1, c2)
                        if r is None:
                            continue
                        if r == 'impossible':
                            imp += 1
                            continue
                        key, K, NEk = r
                        maxitems = max(maxitems, len(key[0]))
                        ok = False
                        for (E, NE, ident) in roots.get(key, ()):
                            if E <= K and NE <= NEk:
                                ok = True
                                hit.add(ident)
                                break
                        if not ok:
                            print('NOT COVERED', n, m, j, c1, c2, key, sorted(K))
                            sys.exit(1)
                        cn += 1
        tot += cn
        print('n=%2d configurations=%7d  covered; certified roots hit so far: %d' % (n, cn, len(hit)), flush=True)
    print('TOTAL configurations=%d (impossible skipped=%d), max items=%d, roots hit=%d of %d'
          % (tot, imp, maxitems, len(hit), nroots))


if __name__ == '__main__':
    main()
