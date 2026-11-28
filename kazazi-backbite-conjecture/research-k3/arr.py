"""Block-level arrangement graphs of a world.

A *valid arrangement* of a world W is an arrangement of its items (segments with a direction) whose every junction
is known to be an edge in every model: a known point-point edge (E plus consecutive points), or a junction that
already occurs in X or in X' (port level: which END of a segment touches which end of its neighbour).
In every model a valid arrangement is a Hamiltonian path.

The junction distance of two arrangements is the number of junctions of the first that are not junctions of the
second; it equals |E(Z) \\ E(Z')| at vertex level in every model (segment interiors are shared).

R_k(W): graph on valid arrangements (up to reversal), with an edge when the junction distance is <= k.
If X and X' lie in one component of R_k(W) then the claim of W follows from statement (L_k):
   "two Hamiltonian paths at edge distance <= k are backbite-equivalent".
"""
from common import closure, norm


def ports(kinds, item, d):
    """(left port, right port) of the item traversed in direction d"""
    if kinds[item] == 'v':
        return (item, 0), (item, 0)
    return ((item, 1), (item, 2)) if d == 1 else ((item, 2), (item, 1))


def junctions(kinds, arr):
    out = set()
    for a, b in zip(arr, arr[1:]):
        r = ports(kinds, *a)[1]
        l = ports(kinds, *b)[0]
        out.add(frozenset((r, l)))
    return frozenset(out)


def known_port_edges(world):
    kinds, Xp, E, NE = world
    k = len(kinds)
    K = set()
    for (a, b) in closure(world):
        K.add(frozenset(((a, 0), (b, 0))))
    K |= junctions(kinds, [(i, 1) for i in range(k)])
    K |= junctions(kinds, list(Xp))
    return K


def canon_arr(kinds, arr):
    a = tuple((i, d if kinds[i] == 's' else 1) for (i, d) in arr)
    r = tuple((i, (-d if kinds[i] == 's' else 1)) for (i, d) in reversed(arr))
    return min(a, r)


def valid_arrangements(world, K=None, cap=200000):
    """all valid arrangements, canonical up to reversal. Returns dict canon -> junction set."""
    kinds = world[0]
    k = len(kinds)
    if K is None:
        K = known_port_edges(world)
    adj = {}
    for e in K:
        p, q = tuple(e) if len(e) == 2 else (next(iter(e)),) * 2
        adj.setdefault(p, set()).add(q); adj.setdefault(q, set()).add(p)
    # which (item, dir) has left port p
    by_left = {}
    for i in range(k):
        for d in ((1, -1) if kinds[i] == 's' else (1,)):
            by_left.setdefault(ports(kinds, i, d)[0], []).append((i, d))
    out = {}
    arr = []; used = [False] * k
    def dfs():
        if len(out) >= cap:
            return
        if len(arr) == k:
            c = canon_arr(kinds, arr)
            if c not in out:
                out[c] = junctions(kinds, c)
            return
        r = ports(kinds, *arr[-1])[1]
        for q in adj.get(r, ()):
            for (j, d) in by_left.get(q, ()):
                if not used[j]:
                    used[j] = True; arr.append((j, d)); dfs(); arr.pop(); used[j] = False
    for i in range(k):
        for d in ((1, -1) if kinds[i] == 's' else (1,)):
            used[i] = True; arr.append((i, d)); dfs(); arr.pop(); used[i] = False
    return out


def jdist(J1, J2):
    return len(J1 - J2)


def component_test(world, kmax=3, K=None):
    """returns the least k <= kmax such that X and X' are connected in R_k(W), else None.
    Also returns the number of valid arrangements."""
    kinds, Xp, E, NE = world
    n = len(kinds)
    V = valid_arrangements(world, K)
    X = canon_arr(kinds, [(i, 1) for i in range(n)])
    Xc = canon_arr(kinds, list(Xp))
    assert X in V and Xc in V, 'X or X\' not valid?'
    if X == Xc:
        return 0, len(V)
    keys = list(V)
    idx = {c: t for t, c in enumerate(keys)}
    Js = [V[c] for c in keys]
    for k in range(1, kmax + 1):
        # union-find over pairs at distance <= k
        par = list(range(len(keys)))
        def f(x):
            while par[x] != x:
                par[x] = par[par[x]]; x = par[x]
            return x
        for a in range(len(keys)):
            for b in range(a + 1, len(keys)):
                if len(Js[a] - Js[b]) <= k:
                    ra, rb = f(a), f(b)
                    if ra != rb:
                        par[ra] = rb
        if f(idx[X]) == f(idx[Xc]):
            return k, len(V)
    return None, len(V)
