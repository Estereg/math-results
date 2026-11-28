"""Pure (L_k) worlds: X = (B_1..B_t), t = k+1 blocks, X' a signed permutation of the blocks breaking all t-1
junctions of X.  Known facts: only that X and X' are Hamiltonian paths (their junctions), no non-edge.
Block shapes: a block end that is an endpoint of a junction of X or X' is a point; a block is a single point (X),
two points (FL), point+segment+point (FSL); an end used by no junction may be a segment end (F, FS, L, SL, S)."""
from itertools import permutations, product
from common import canon_world, norm
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'proof'))
from prover import B


def signed_perms(t):
    for perm in permutations(range(t)):
        for signs in product((1, -1), repeat=t):
            yield tuple(zip(perm, signs))


def breaks_all(seq, t):
    pos = {b: (p, s) for p, (b, s) in enumerate(seq)}
    for b in range(t - 1):
        (p1, s1), (p2, s2) = pos[b], pos[b + 1]
        if s1 == 1 and s2 == 1 and p2 == p1 + 1: return False
        if s1 == -1 and s2 == -1 and p2 == p1 - 1: return False
    return True


def build(t, seq, shapes):
    """shapes[b] in X,FL,FSL,F,FS,L,SL,S. Returns canonical world or None (if contradictory: a loop)."""
    kinds = {}; nid = [0]
    def new(k):
        i = nid[0]; nid[0] += 1; kinds[i] = k; return i
    items = []; first = {}; last = {}
    for b in range(t):
        st = shapes[b]; its = []
        if st == 'X':
            x = new('v'); its = [x]; first[b] = last[b] = x
        else:
            if 'F' in st: f = new('v'); its.append(f); first[b] = f
            else: first[b] = None
            if 'S' in st: its.append(new('s'))
            if 'L' in st: l = new('v'); its.append(l); last[b] = l
            else: last[b] = None
        items.append(its)
    X = [(i, 1) for its in items for i in its]
    Xp = []
    for (b, s) in seq:
        its = items[b] if s == 1 else items[b][::-1]
        Xp += [(i, s) for i in its]
    E = set()
    for (b, s), (b2, s2) in zip(seq, seq[1:]):
        x = last[b] if s == 1 else first[b]
        y = first[b2] if s2 == 1 else last[b2]
        if x is None or y is None: return 'bad'
        if x == y: return None
        E.add(norm(x, y))
    bb = B(kinds, X, Xp, E, set())
    c = bb.canon()
    if c is None: return None
    return c[0]


def used_ends(t, seq):
    """which block ends are endpoints of junctions of X or X'"""
    used = set()
    for b in range(t - 1):
        used.add((b, 'L')); used.add((b + 1, 'F'))
    for (b, s), (b2, s2) in zip(seq, seq[1:]):
        used.add((b, 'L' if s == 1 else 'F')); used.add((b2, 'F' if s2 == 1 else 'L'))
    return used


def pure_worlds(k):
    t = k + 1
    out = {}
    for seq in signed_perms(t):
        if not breaks_all(seq, t): continue
        used = used_ends(t, seq)
        opts = []
        for b in range(t):
            f = (b, 'F') in used; l = (b, 'L') in used
            if f and l: opts.append(['X', 'FL', 'FSL'])
            elif f: opts.append(['F', 'FS'])
            elif l: opts.append(['L', 'SL'])
            else: opts.append(['S'])
        for shapes in product(*opts):
            w = build(t, seq, shapes)
            if w is None or w == 'bad': continue
            cw = canon_world(w)
            # distance must still be exactly k (single-point blocks may re-glue)
            from common import pattern
            if len(pattern(w)) - 1 != k: continue
            out.setdefault(cw, (w, seq, shapes))
    return out

if __name__ == '__main__':
    from common import pattern
    for k in (1, 2, 3, 4):
        pw = pure_worlds(k)
        pats = {pattern(w) for (w, s, sh) in pw.values()}
        print('L%d: %d pure worlds up to symmetry, %d block patterns' % (k, len(pw), len(pats)))
