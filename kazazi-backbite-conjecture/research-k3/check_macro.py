#!/usr/bin/env python3
"""Independent checker for the macro-calculus derivations of research-k3.

It does not import arr.py, search.py or prover*.py.  Splits are checked with the case enumeration of
proof/verify.py (verify.cases / verify.implied, the clean-room verifier of the original certificates).
Leaves are checked by the code below, written separately from arr.py:

  leaf ('leaf', W, chain), level k:  chain[0] = X and chain[-1] = X' (up to reversal); every chain element is an
  arrangement of the items of W all of whose junctions are KNOWN (a pair of points known adjacent, or a
  port-level junction of X or of X'); consecutive elements have junction distance <= k.

Usage:  check_macro.py [--ore]     checks out_pure_L2*.pkl (k=1), out_pure_L3*.pkl (k=2), out_roots.pkl (k=3)
"""
import sys, pickle
import common                       # sets sys.path for proof/
import verify

ORE = '--ore' in sys.argv
verify.ORE = ORE


class Bad(Exception):
    pass


def expand(kinds, arr):
    """port tokens of an arrangement: a point p -> ('p', p); a segment s -> ('F', s), ('L', s) in traversal order"""
    toks = []
    for (i, d) in arr:
        if kinds[i] == 'v':
            toks.append([('p', i)])
        else:
            toks.append([('F', i), ('L', i)] if d == 1 else [('L', i), ('F', i)])
    return toks


def junction_set(kinds, arr):
    toks = expand(kinds, arr)
    out = set()
    for a, b in zip(toks, toks[1:]):
        out.add(frozenset((a[-1], b[0])))
    return out


def point_closure(world):
    kinds, Xp, E, NE = world
    k = len(kinds)
    S = set(frozenset((('p', a), ('p', b))) for (a, b) in E)
    for arr in ([(i, 1) for i in range(k)], list(Xp)):
        for x, y in zip(arr, arr[1:]):
            if kinds[x[0]] == 'v' and kinds[y[0]] == 'v':
                S.add(frozenset((('p', x[0]), ('p', y[0]))))
    return S


def is_arrangement(kinds, arr):
    return sorted(i for i, d in arr) == list(range(len(kinds))) and all(d in (1, -1) for i, d in arr)


def same_path(kinds, a, b):
    def fx(p):
        return tuple((i, d if kinds[i] == 's' else 1) for (i, d) in p)
    def rv(p):
        return tuple((i, -d if kinds[i] == 's' else 1) for (i, d) in reversed(p))
    return fx(a) == fx(b) or fx(a) == fx(rv(b))


def check_leaf(world, chain, k, stats):
    kinds, Xp, E, NE = world
    n = len(kinds)
    if set(E) & set(NE):
        raise Bad('contradictory leaf')
    X = [(i, 1) for i in range(n)]
    known = point_closure(world) | junction_set(kinds, X) | junction_set(kinds, Xp)
    if not same_path(kinds, chain[0], X) or not same_path(kinds, chain[-1], Xp):
        raise Bad('chain does not go from X to X\'')
    Js = []
    for z in chain:
        if not is_arrangement(kinds, z):
            raise Bad('not an arrangement')
        J = junction_set(kinds, z)
        if not J <= known:
            raise Bad('unknown junction in %s' % (z,))
        Js.append(J)
    for a, b in zip(Js, Js[1:]):
        if len(a - b) > k:
            raise Bad('step longer than %d' % k)
        stats['steps'] += 1
        stats['maxstep'] = max(stats['maxstep'], len(a - b))
    stats['leaves'] += 1


def closure_E(world):
    kinds, Xp, E, NE = world
    k = len(kinds)
    E2 = set(E)
    for arr in ([(i, 1) for i in range(k)], list(Xp)):
        for s in range(k - 1):
            a, b = arr[s][0], arr[s + 1][0]
            if kinds[a] == 'v' and kinds[b] == 'v':
                E2.add(verify.norm((a, b)))
    return E2


def check_tree(t, k, stats, memo):
    key = id(t)
    if key in memo:
        return
    w = t[1]
    if t[0] == 'leaf':
        check_leaf(w, t[2], k, stats)
        memo.add(key)
        return
    _, _, Y, c, c2, children = t
    kinds, Xp, E, NE = w
    if not is_arrangement(kinds, Y):
        raise Bad('Y not an arrangement')
    if c != 'A' and kinds[c] != 'v':
        raise Bad('c not a point')
    if c2 != 'B' and kinds[c2] != 'v':
        raise Bad('c2 not a point')
    if c == 'A' and kinds[Y[0][0]] == 'v':
        c = Y[0][0]
    if c2 == 'B' and kinds[Y[-1][0]] == 'v':
        c2 = Y[-1][0]
    kids = [ch[1] for (_, ch) in children]
    ncase = 0
    for case in verify.cases((kinds, Xp, closure_E(w), set(NE)), list(Y), c, c2):
        ncase += 1
        if case[2] & case[3]:
            continue
        if not any(verify.implied(case, kw) for kw in kids):
            raise Bad('case not covered')
    stats['splits'] += 1
    stats['cases'] += ncase
    for (_, ch) in children:
        check_tree(ch, k, stats, memo)
    memo.add(key)


def run(fn, k, root_check=None):
    stats = {'roots': 0, 'splits': 0, 'cases': 0, 'leaves': 0, 'steps': 0, 'maxstep': 0}
    data = pickle.load(open(fn, 'rb'))
    if isinstance(data, dict):           # roots: {(class, shape): (world, chain)}
        for key, (w, ch) in data.items():
            check_leaf(w, ch, k, stats)
            stats['roots'] += 1
    else:
        for (cw, d, size, cert, seq, shapes) in data:
            if cert is None:
                raise Bad('open world %s %s' % (seq, shapes))
            if root_check:
                root_check(cert[1], seq, shapes)
            check_tree(cert, k, stats, set())
            stats['roots'] += 1
    print(fn, 'level', k, 'OK', stats)


if __name__ == '__main__':
    import pure
    sfx = '_ore' if ORE else ''
    def rc(k):
        def f(w, seq, shapes):
            if pure.build(k + 1, seq, shapes) != w:
                raise Bad('root is not the pure world it claims to be')
        return f
    # the list of pure worlds must be exactly the list that pure.py generates (completeness is tested separately)
    for k in (2, 3):
        data = pickle.load(open('out_pure_L%d%s.pkl' % (k, sfx), 'rb'))
        got = {common.canon_world(r[3][1]) for r in data}
        want = set(pure.pure_worlds(k))
        if got != want:
            raise Bad('L%d: certified roots differ from the generated pure worlds' % k)
        run('out_pure_L%d%s.pkl' % (k, sfx), k - 1, rc(k))
    if not ORE:
        run('out_roots.pkl', 3)
        # the root worlds are exactly those of the stored certificates (which verify.py --roots ties to gen_lemmas)
        roots = pickle.load(open('out_roots.pkl', 'rb'))
        n = 0
        for ci, cls, store in common.all_classes():
            for st, t in store.items():
                if roots[(ci, st)][0] != t[1]:
                    raise Bad('root world mismatch')
                n += 1
        print('root worlds matched with certs/:', n)
