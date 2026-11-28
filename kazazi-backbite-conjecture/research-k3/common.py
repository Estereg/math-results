"""Shared helpers for research-k3.

Certificates are read ONLY through proof/verify.py's restricted unpickler (refuses every global).
World format (as in proof/verify.py): (kinds, Xp, E, NE); kinds[i] in {'v','s'} for the items of X in X order,
Xp = tuple of (item, dir), E / NE = sets of pairs (i<j) of points.
"""
import os, sys, gzip, glob

HERE = os.path.dirname(os.path.abspath(__file__))
PROOF = os.path.join(HERE, '..', 'proof')
sys.path.insert(0, PROOF)
import verify  # noqa: E402  (only for verify.Restricted; verify imports nothing from the prover)


def load_class(ci, ore=False):
    d = 'certs_ore' if ore else 'certs'
    fn = os.path.join(PROOF, d, 'class_%02d.pkl.gz' % ci)
    with gzip.open(fn, 'rb') as f:
        cls, store = verify.Restricted(f).load()
    return cls, store


def all_classes(ore=False):
    files = sorted(glob.glob(os.path.join(PROOF, 'certs_ore' if ore else 'certs', 'class_*.pkl.gz')))
    for fn in files:
        ci = int(fn.split('_')[-1].split('.')[0])
        cls, store = load_class(ci, ore)
        yield ci, cls, store


def norm(a, b):
    return (a, b) if a < b else (b, a)


def closure(world):
    """E plus consecutive points of X and X' (the 'known adjacent' relation of the calculus)."""
    kinds, Xp, E, NE = world
    E2 = set(E)
    k = len(kinds)
    for t in range(k - 1):
        if kinds[t] == 'v' and kinds[t + 1] == 'v':
            E2.add((t, t + 1))
    for t in range(k - 1):
        a, b = Xp[t][0], Xp[t + 1][0]
        if kinds[a] == 'v' and kinds[b] == 'v':
            E2.add(norm(a, b))
    return E2


# ----------------------------------------------------------------- block pattern of a world
def blocks(world):
    """Maximal runs of X items that are traversed contiguously, in one direction, by X'.
    Returns (blocks, Xp_blocks): blocks = list of lists of item ids (X order);
    Xp_blocks = list of (block index, sign) in X' order; sign 0 for a block that is a single point."""
    kinds, Xp, E, NE = world
    k = len(kinds)
    pos = {i: p for p, (i, d) in enumerate(Xp)}
    dr = {i: d for (i, d) in Xp}
    def glued(i):
        a, b = i, i + 1
        if pos[b] == pos[a] + 1:
            want = 1
        elif pos[b] == pos[a] - 1:
            want = -1
        else:
            return False
        return all(kinds[x] == 'v' or dr[x] == want for x in (a, b)), want
    bl = [[0]]
    bdir = [None]
    for i in range(k - 1):
        g = glued(i)
        if g and g[0] and (bdir[-1] is None or bdir[-1] == g[1]):
            bl[-1].append(i + 1); bdir[-1] = g[1]
        else:
            bl.append([i + 1]); bdir.append(None)
    of = {}
    for b, items in enumerate(bl):
        for i in items:
            of[i] = b
    seq = []
    for (i, d) in Xp:
        b = of[i]
        if seq and seq[-1][0] == b:
            continue
        items = bl[b]
        if len(items) == 1:
            s = 0 if kinds[items[0]] == 'v' else d
        else:
            s = bdir[b]
        seq.append((b, s))
    assert len(seq) == len(bl), (world, bl, seq)
    return bl, seq


def _rev_seq(seq):
    return [(b, -s) for (b, s) in reversed(seq)]


def _relabel(A, B):
    """relabel so that A = (0+,1+,...); returns B in the new labels"""
    lab = {}
    flip = {}
    for p, (b, s) in enumerate(A):
        lab[b] = p; flip[b] = s if s != 0 else 1
    return tuple((lab[b], s * flip[b]) for (b, s) in B)


def canon_pair(A, B, symmetric=True):
    """canonical form of the unordered pair of signed sequences {A, B} up to reversing either sequence
    (a path is its reversal) and, if symmetric, exchanging A and B."""
    best = None
    pairs = [(A, B), (B, A)] if symmetric else [(A, B)]
    for (P, Q) in pairs:
        for PP in (list(P), _rev_seq(P)):
            for QQ in (list(Q), _rev_seq(Q)):
                c = _relabel(PP, QQ)
                if best is None or c < best:
                    best = c
    return best


def pattern(world, symmetric=True):
    """signed permutation of the maximal common blocks, up to the symmetries of the claim X ~ X'."""
    bl, seq = blocks(world)
    A = [(b, 1 if len(bl[b]) > 1 or world[0][bl[b][0]] == 's' else 0) for b in range(len(bl))]
    return canon_pair(A, seq, symmetric)


def tree_nodes(t):
    seen = set(); out = []
    stack = [t]
    while stack:
        x = stack.pop()
        if id(x) in seen:
            continue
        seen.add(id(x)); out.append(x)
        if x[0] == 'go':
            for _, ch in x[5]:
                stack.append(ch)
    return out


def depth(t, memo=None):
    if memo is None:
        memo = {}
    if id(t) in memo:
        return memo[id(t)]
    if t[0] == 'goal':
        r = 0
    else:
        r = 1 + max(depth(ch, memo) for _, ch in t[5])
    memo[id(t)] = r
    return r


def show(world):
    kinds, Xp, E, NE = world
    def nm(i):
        return ('v%d' if kinds[i] == 'v' else 'S%d') % i
    s = 'X=(' + ' '.join(nm(i) for i in range(len(kinds))) + ")  X'=(" + ' '.join(('-' if (d < 0 and kinds[i] == 's') else '') + nm(i) for i, d in Xp) + ')'
    s += '  E=' + ','.join('%d~%d' % e for e in sorted(E))
    if NE:
        s += '  N=' + ','.join('%d|%d' % e for e in sorted(NE))
    return s


def pstr(kinds, p):
    def nm(i):
        return ('v%d' if kinds[i] == 'v' else 'S%d') % i
    return '(' + ' '.join(('-' if (d < 0 and kinds[i] == 's') else '') + nm(i) for i, d in p) + ')'


def canon_world(world, symmetric=True):
    """canonical form of a world up to reversal of X, reversal of X' and (if symmetric) exchange of X and X'.
    The claim X ~ X' is invariant under these operations, so worlds in one orbit need one proof."""
    kinds, Xp, E, NE = world
    k = len(kinds)
    X = [(i, 1) for i in range(k)]
    Xp = list(Xp)
    def rv(seq):
        return [(i, -d) for (i, d) in reversed(seq)]
    best = None
    bases = [(X, Xp), (rv(X), Xp)]
    if symmetric:
        bases += [(Xp, X), (rv(Xp), X)]
    for (Bs, Ot) in bases:
        lab = {}; fl = {}
        for p, (i, d) in enumerate(Bs):
            lab[i] = p; fl[i] = d
        nk = tuple(kinds[i] for (i, d) in Bs)
        cands = []
        for O in (Ot, rv(Ot)):
            cands.append(tuple((lab[i], (d * fl[i]) if kinds[i] == 's' else 1) for (i, d) in O))
        nXp = min(cands)
        nE = tuple(sorted(norm(lab[a], lab[b]) for (a, b) in E))
        nN = tuple(sorted(norm(lab[a], lab[b]) for (a, b) in NE))
        c = (nk, nXp, nE, nN)
        if best is None or c < best:
            best = c
    return best
