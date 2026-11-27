"""Referee's independent derivation of the classes and worlds of REPORT section 5.

Written from the text of REPORT.md sections 2, 3, 5 only (before looking at the
author's gen_lemmas.py).

A *world* is represented canonically as
    items : tuple of 'P' (point) / 'S' (segment); item i is the i-th item of X
            (so X is the identity arrangement, every segment in direction +1)
    Xp    : tuple of (item, dir)  -- the arrangement X'
    E     : frozenset of frozenset({a,b}) of points known adjacent
    N     : frozenset of frozenset({a,b}) of points known non-adjacent
"""
from itertools import product

# ------------------------------------------------------------------ classes
def my_classes():
    """All (k, e, cw, c1, c2).

    k   number of pieces K_1..K_k of P (3 <= k <= 5)
    e   boundary of P carrying the non-edge (u = last K_e, v = first K_{e+1})
    cw  boundary j-1 of P (cut of the move), cw != e
    c1  exit index of P as a piece boundary of P, 0..k, != e
    c2  exit index of P' as a piece boundary of P' = (K_cw^R..K_1^R,K_{cw+1}..K_k)
    constraint: every internal boundary 1..k-1 of P is one of e, cw, c1, c2*
    where c2* is the boundary of P corresponding to c2.
    """
    out = []
    for k in (3, 4, 5):
        for e in range(1, k):
            for cw in range(1, k):
                if cw == e:
                    continue
                ep = cw - e if e < cw else e          # boundary of P' carrying the non-edge
                for c1 in range(0, k + 1):
                    if c1 == e:
                        continue
                    for c2 in range(0, k + 1):
                        if c2 == ep:
                            continue
                        c2s = c2_star(cw, c2)
                        marked = {e, cw, c1, c2s}
                        if all(b in marked for b in range(1, k)):
                            out.append((k, e, cw, c1, c2))
    return out


def c2_star(cw, c2):
    """boundary of P corresponding to boundary c2 of P'."""
    if c2 < cw:
        return cw - c2          # (c2 = 0 -> boundary cw of P)
    if c2 == cw:
        return 0                # the new junction (p_1, p_j) <-> "boundary 0" of P
    return c2


# ------------------------------------------------------------------ worlds
F, L = 'F', 'L'


def first(op):
    K, d = op
    return (K, F) if d > 0 else (K, L)


def last(op):
    K, d = op
    return (K, L) if d > 0 else (K, F)


def exit_of(S, eps, c):
    """Exit definition of REPORT section 2 on a sequence S of oriented pieces,
    non-edge at boundary eps (ubar = last S_eps, vbar = first S_{eps+1}).
    Returns (hypotheses, exit sequence).  1-based boundaries."""
    k = len(S)
    ub, vb = last(S[eps - 1]), first(S[eps])
    hyp = []
    rv = lambda seq: [(K, -d) for (K, d) in reversed(seq)]
    assert c != eps and 0 <= c <= k
    if c < eps:
        hyp.append((vb, first(S[c])))                 # vbar ~ first(S_{c+1})
        if c != 0:
            hyp.append((ub, last(S[c - 1])))          # ubar ~ last(S_c)
        ex = S[:c] + rv(S[c:eps]) + S[eps:]
    else:
        hyp.append((ub, last(S[c - 1])))              # ubar ~ last(S_c)
        if c != k:
            hyp.append((vb, first(S[c])))             # vbar ~ first(S_{c+1})
        ex = S[:eps] + rv(S[eps:c]) + S[c:]
    return hyp, ex


def class_data(cls):
    """hypotheses (pairs of piece-end references), u, v, X, X' as oriented piece seqs."""
    k, e, cw, c1, c2 = cls
    S = [(i, +1) for i in range(1, k + 1)]
    u, v = (e, L), (e + 1, F)
    hyp = [((1, F), (cw + 1, F))]                     # p_1 ~ p_j
    h1, X = exit_of(S, e, c1)
    Sp = [(i, -1) for i in range(cw, 0, -1)] + [(i, +1) for i in range(cw + 1, k + 1)]
    ep = cw - e if e < cw else e
    # roles in P': (ubar,vbar) = (last S'_ep, first S'_{ep+1})
    h2, Xp = exit_of(Sp, ep, c2)
    return hyp + h1 + h2, u, v, X, Xp


def piece_options(mF, mL):
    """possible item lists (in + direction) of a piece, entries ('P',ends) / ('S',)"""
    if mF and mL:
        return [[('P', 'FL')], [('P', 'F'), ('P', 'L')], [('P', 'F'), ('S',), ('P', 'L')]]
    if mF:
        return [[('P', 'F')], [('P', 'F'), ('S',)]]
    if mL:
        return [[('P', 'L')], [('S',), ('P', 'L')]]
    return [[('S',)]]


def piece_option_for_length(mF, mL, length):
    """index of the option realised by a concrete piece of the given length."""
    if mF and mL:
        return 0 if length == 1 else (1 if length == 2 else 2)
    if mF or mL:
        return 0 if length == 1 else 1
    return 0


def mentioned(cls):
    hyp, u, v, X, Xp = class_data(cls)
    ment = {u, v}
    for a, b in hyp:
        ment.add(a)
        ment.add(b)
    return ment


def build_world(cls, shape):
    """shape: tuple of option indices, one per piece.  Returns None if the shape
    is contradictory (a hypothesis would require u ~ v), else the canonical
    world (items, Xp, E, N) together with the piece->item layout."""
    k = cls[0]
    hyp, u, v, X, Xp = class_data(cls)
    ment = mentioned(cls)
    layout = {}                      # piece -> list of local item ids (in + direction)
    ref = {}                         # (piece,end) -> local item id
    kinds = {}
    nid = 0
    for K in range(1, k + 1):
        opts = piece_options((K, F) in ment, (K, L) in ment)
        its = opts[shape[K - 1]]
        ids = []
        for it in its:
            kinds[nid] = it[0]
            if it[0] == 'P':
                for endc in it[1]:
                    ref[(K, endc)] = nid
            ids.append(nid)
            nid += 1
        layout[K] = ids
    pu, pv = ref[u], ref[v]
    E = set()
    for a, b in hyp:
        x, y = ref[a], ref[b]
        assert x != y, "loop hypothesis"
        if {x, y} == {pu, pv}:
            return None              # contradictory shape
        E.add(frozenset((x, y)))

    def expand(seq):
        out = []
        for K, d in seq:
            ids = layout[K] if d > 0 else layout[K][::-1]
            out.extend((i, d if kinds[i] == 'S' else 1) for i in ids)
        return out

    # further true hypotheses: consecutive vertices of P other than (u,v) are adjacent in F
    # ("the pieces are paths of F and consecutive pieces are joined by an edge of F,
    #   except K_e -> K_{e+1}").  Kept separately in EP.
    Pseq = [i for K in range(1, k + 1) for i in layout[K]]
    EPl = set()
    for x, y in zip(Pseq, Pseq[1:]):
        if kinds[x] == 'P' and kinds[y] == 'P' and {x, y} != {pu, pv}:
            EPl.add(frozenset((x, y)))
    Xe, Xpe = expand(X), expand(Xp)
    assert sorted(i for i, _ in Xe) == list(range(nid)) == sorted(i for i, _ in Xpe)
    # canonical renaming: position in X; segment direction relative to X
    pos = {i: t for t, (i, _) in enumerate(Xe)}
    dirX = {i: d for (i, d) in Xe}
    items = tuple(kinds[i] for i, _ in Xe)
    Xp_c = tuple((pos[i], d * dirX[i]) for i, d in Xpe)
    Ec = frozenset(frozenset(pos[x] for x in pr) for pr in E)
    Nc = frozenset([frozenset((pos[pu], pos[pv]))])
    # layout in canonical names (piece -> list of (item, dir) in + direction of the piece)
    lay = {K: [(pos[i], dirX[i]) for i in layout[K]] for K in layout}
    EPc = frozenset(frozenset(pos[x] for x in pr) for pr in EPl)
    return dict(items=items, Xp=Xp_c, E=Ec, N=Nc, EP=EPc, layout=lay, cls=cls, shape=tuple(shape))


def all_worlds():
    out = []
    for cls in my_classes():
        k = cls[0]
        ment = mentioned(cls)
        ranges = [range(len(piece_options((K, F) in ment, (K, L) in ment))) for K in range(1, k + 1)]
        for shape in product(*ranges):
            w = build_world(cls, shape)
            if w is not None:
                out.append(w)
    return out


def world_key(w):
    return (w['items'], w['Xp'], w['E'], w['N'])


if __name__ == '__main__':
    cl = my_classes()
    from collections import Counter
    print('classes:', len(cl), dict(Counter(c[0] for c in cl)))
    ws = all_worlds()
    print('worlds:', len(ws))
    print('distinct canonical worlds:', len({world_key(w) for w in ws}))
    print('max items:', max(len(w['items']) for w in ws))
    per = Counter(w['cls'] for w in ws)
    for c in cl:
        print(c, per[c])
