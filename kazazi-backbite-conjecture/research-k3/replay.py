#!/usr/bin/env python3
"""Concrete end-to-end test of the hierarchy  L1 => L2 => L3 => Key Lemma  on actual graphs.

For a pair (X, X') of Hamiltonian paths of a concrete graph G at edge distance d <= 3, `walk(X, X')` produces an
explicit sequence of backbites of G from X to X':
  d = 0, 1 : directly (one backbite, or a rotation = sequence of backbites);
  d = 2, 3 : the pair is decomposed into maximal common blocks, its pure world is looked up in out_pure_L{d}*.pkl,
             a model of the certified root world is found by brute force, and the derivation is REPLAYED:
             at a split the concrete Y, c, c' are computed, Lemma 1 (or 1') is checked in G and a child world
             having a model is chosen; at a leaf the chain is concretised, every element is checked to be a
             Hamiltonian path of G, and consecutive elements (distance <= d-1) are joined recursively.
Every produced move is finally re-checked to be a legal backbite of G (Kazazi's definition, k >= 3).

Modes:
  pairs  : for every graph on stdin, up to R random paths X (all paths if R = 0) and ALL X' at distance 2 or 3.
  kl     : Key Lemma configurations (F, u, v, P, j, c1, c2) for every graph on stdin and every non-edge, up to R
           random paths P per (u, v) (all if R = 0): X = E_c1(P), X' = E_c2(P'), the root chain of out_roots.pkl
           is concretised and every L3/L2/L1 step replayed as above.
usage: replay.py pairs|kl R [--ore] < graphs.g6
"""
import sys, pickle, random, itertools
import common
from common import canon_world
import pure

ORE = '--ore' in sys.argv
SFX = '_ore' if ORE else ''


class Fail(Exception):
    pass


def read_g6(line):
    line = line.strip(); n = ord(line[0]) - 63; bits = []
    for ch in line[1:]:
        x = ord(ch) - 63
        bits += [(x >> s) & 1 for s in (5, 4, 3, 2, 1, 0)]
    adj = [set() for _ in range(n)]; t = 0
    for j in range(1, n):
        for i in range(j):
            if bits[t]:
                adj[i].add(j); adj[j].add(i)
            t += 1
    return n, adj


def ham_paths(n, adj):
    out = []
    def dfs(p, used):
        if len(p) == n:
            if p[0] < p[-1]:
                out.append(tuple(p))
            return
        for y in adj[p[-1]]:
            if not used >> y & 1:
                p.append(y); dfs(p, used | 1 << y); p.pop()
    for s in range(n):
        dfs([s], 1 << s)
    return out


def edges(p):
    return {frozenset((p[i], p[i + 1])) for i in range(len(p) - 1)}


def dist(p, q):
    return len(edges(p) - edges(q))


def is_ham(adj, p, n):
    return len(p) == n and len(set(p)) == n and all(p[i + 1] in adj[p[i]] for i in range(n - 1))


# ------------------------------------------------------------------ L1 and backbite checking
def is_backbite(adj, p, q):
    n = len(p)
    for pp in (list(p), list(p)[::-1]):
        for k in range(2, n):
            if pp[k] in adj[pp[0]]:
                r = pp[k - 1::-1] + pp[k:]
                if r == list(q) or r == list(q)[::-1]:
                    return True
    return False


def l1_walk(adj, p, q):
    """explicit backbites from p to q, dist(p, q) <= 1"""
    p = list(p); q = list(q)
    if p == q or p == q[::-1]:
        return [p]
    n = len(p)
    for pp in (p, p[::-1]):
        for k in range(2, n):
            if pp[k] in adj[pp[0]]:
                r = pp[k - 1::-1] + pp[k:]
                if r == q or r == q[::-1]:
                    return [pp, r]
    # rotation: ends adjacent, q is a cyclic shift (F2): repeat the backbite at the last vertex with target the first
    if p[-1] in adj[p[0]]:
        cur = p; out = [cur]
        for _ in range(n):
            cur = cur[1:] + cur[:1]
            out.append(cur)
            if cur == q or cur == q[::-1]:
                return out
    raise Fail('L1 failed (distance %d)' % dist(p, q))


# ------------------------------------------------------------------ pure-world certificates
CERTS = {}
for k in (2, 3):
    for (cw, d, size, cert, seq, shapes) in pickle.load(open('out_pure_L%d%s.pkl' % (k, SFX), 'rb')):
        CERTS[cw] = cert


def blocks_of(X, Xp):
    """maximal common blocks of X (list of vertex lists, X order) and X' as a signed block sequence"""
    pos = {v: i for i, v in enumerate(Xp)}
    bl = [[X[0]]]; dirs = [0]
    for a, b in zip(X, X[1:]):
        dd = pos[b] - pos[a]
        if abs(dd) == 1 and (dirs[-1] == 0 or dirs[-1] == dd):
            bl[-1].append(b); dirs[-1] = dd
        else:
            bl.append([b]); dirs.append(0)
    of = {v: t for t, B in enumerate(bl) for v in B}
    seq = []
    for v in Xp:
        t = of[v]
        if seq and seq[-1][0] == t:
            continue
        B = bl[t]
        if len(B) == 1:
            s = 1
        else:
            s = 1 if pos[B[1]] > pos[B[0]] else -1
        seq.append((t, s))
    return bl, seq


def pure_key(X, Xp):
    bl, seq = blocks_of(X, Xp)
    t = len(bl)
    used = pure.used_ends(t, seq)
    shapes = []
    for b, B in enumerate(bl):
        f = (b, 'F') in used; l = (b, 'L') in used; L = len(B)
        if f and l: shapes.append('X' if L == 1 else 'FL' if L == 2 else 'FSL')
        elif f: shapes.append('F' if L == 1 else 'FS')
        elif l: shapes.append('L' if L == 1 else 'SL')
        else: shapes.append('S')
    w = pure.build(t, tuple(seq), tuple(shapes))
    return canon_world(w)


def models(world, adj, Xc, Xpc):
    """all assignments item -> run of Xc (in X order) making (adj, Xc, Xpc) a model of world (Xpc up to reversal)"""
    kinds, Xp, E, NE = world
    k = len(kinds); n = len(Xc)
    segs = [i for i in range(k) if kinds[i] == 's']
    extra = n - k
    if extra < 0 or (not segs and extra):
        return
    for comp in (itertools.product(range(extra + 1), repeat=len(segs)) if segs else [()]):
        if sum(comp) != extra:
            continue
        runs = {}; pos = 0; si = 0
        for i in range(k):
            L = 1
            if kinds[i] == 's':
                L = 1 + comp[si]; si += 1
            runs[i] = Xc[pos:pos + L]; pos += L
        if any(runs[b][0] not in adj[runs[a][0]] for (a, b) in E):
            continue
        if any(runs[b][0] in adj[runs[a][0]] for (a, b) in NE):
            continue
        xp = conc(runs, Xp)
        if xp == list(Xpc) or xp == list(Xpc)[::-1]:
            yield runs


def conc(runs, arr):
    out = []
    for (i, d) in arr:
        r = list(runs[i])
        out += r if d == 1 else r[::-1]
    return out


STATS = {'splits': 0, 'leaves': 0, 'pairs': 0, 'moves': 0}


def replay_tree(t, adj, runs, Xc, Xpc, level, n):
    """returns a list of concrete paths from Xc to Xpc (each consecutive pair at distance <= level-1, to be refined)"""
    w = t[1]
    kinds = w[0]
    if t[0] == 'leaf':
        STATS['leaves'] += 1
        zs = [conc(runs, z) for z in t[2]]
        for z in zs:
            if not is_ham(adj, z, n):
                raise Fail('leaf arrangement is not a Hamiltonian path of G')
        for a, b in zip(zs, zs[1:]):
            if dist(a, b) > level - 1:
                raise Fail('leaf step too long')
        return zs
    STATS['splits'] += 1
    _, _, Y, c, c2, children = t
    Yc = conc(runs, Y)
    cv = Yc[0] if c == 'A' else runs[c][0]
    c2v = Yc[-1] if c2 == 'B' else runs[c2][0]
    if ORE:
        if cv == c2v:
            raise Fail("Ore split with c = c'")
        holds = c2v in adj[cv]
        if not holds and len(adj[cv]) + len(adj[c2v]) < n:
            raise Fail('Ore condition fails?')
    holds_l1 = (cv != Yc[0] and Yc[0] in adj[cv]) or (c2v != Yc[-1] and Yc[-1] in adj[c2v]) or \
        any(Yc[i + 1] in adj[cv] and Yc[i] in adj[c2v] for i in range(n - 1))
    if not holds_l1 and not (ORE and c2v in adj[cv]):
        raise Fail('Lemma 1 fails in G?!')
    for desc, ch in children:
        for r in models(ch[1], adj, Xc, Xpc):
            return replay_tree(ch, adj, r, Xc, Xpc, level, n)
    raise Fail('no child world has a model: split not exhaustive')


def walk(adj, n, X, Xp):
    """explicit backbite walk from X to Xp (lists of vertex lists)"""
    d = dist(X, Xp)
    if d <= 1:
        return l1_walk(adj, X, Xp)
    if d > 3:
        raise Fail('distance > 3')
    STATS['pairs'] += 1
    key = pure_key(list(X), list(Xp))
    if key not in CERTS:
        raise Fail('pure world not in the certified list')
    cert = CERTS[key]
    for (A, B) in ((X, Xp), (Xp, X), (X[::-1], Xp), (Xp[::-1], X)):
        for r in models(cert[1], adj, list(A), list(B)):
            zs = replay_tree(cert, adj, r, list(A), list(B), d, n)
            out = [list(A)]
            for a, b in zip(zs, zs[1:]):
                out += walk(adj, n, a, b)[1:]
            if (A, B) in ((Xp, X), (Xp[::-1], X)):
                out = out[::-1]
            return out
    raise Fail('no model of the certified pure world')


def check_walk(adj, n, ws, X, Xp):
    a = ws[0]; b = ws[-1]
    if not (list(a) in (list(X), list(X)[::-1]) and list(b) in (list(Xp), list(Xp)[::-1])):
        raise Fail('walk endpoints wrong')
    for p, q in zip(ws, ws[1:]):
        if p == q or p == q[::-1]:
            continue
        if not is_backbite(adj, p, q):
            raise Fail('illegal move')
        STATS['moves'] += 1


def neighbours_upto3(adj, n, X, pathset):
    """all Hamiltonian paths X' of G with 2 <= dist(X, X') <= 3 (from the set of all paths)"""
    EX = edges(X)
    for q in pathset:
        if 2 <= len(EX - edges(q)) <= 3:
            yield q


# ------------------------------------------------------------------ Key Lemma configurations
def exits(adj, P, m):
    """exits of P (vertex list), u = P[m-1], v = P[m] (1-based m), as dict c -> path"""
    n = len(P); u = P[m - 1]; v = P[m]; out = {}
    for c in range(0, n + 1):
        if c == m:
            continue
        if c < m:
            if P[c] in adj[v] and (c == 0 or P[c - 1] in adj[u]):
                out[c] = P[:c] + P[c:m][::-1] + P[m:]
        else:
            if P[c - 1] in adj[u] and (c == n or P[c] in adj[v]):
                out[c] = P[:m] + P[m:c][::-1] + P[c:]
    return out


def kl_mode(R, rng):
    """configurations as in proof/exhaustive_small.py; the class/shape of a configuration is computed from its
    positions with gen_lemmas (only to find WHICH root world it belongs to; the model is then checked concretely)."""
    from gen_lemmas import classes, build as gbuild
    roots = pickle.load(open('out_roots.pkl', 'rb'))
    cl = classes(); clidx = {c: i for i, c in enumerate(cl)}
    usedports = {}; byworld = {}
    for key, (w, ch) in roots.items():
        byworld.setdefault(w, ch)
    tot = {'graphs': 0, 'configs': 0}
    for line in sys.stdin:
        n, adj = read_g6(line)
        tot['graphs'] += 1
        for u in range(n):
            for v in range(n):
                if u == v or v in adj[u]:
                    continue
                J = [set(a) for a in adj]; J[u].add(v); J[v].add(u)
                Ps = [list(p) for p in ham_paths(n, J)]
                Ps = [p for p in Ps + [p[::-1] for p in Ps] if any(p[i] == u and p[i + 1] == v for i in range(n - 1))]
                if R and len(Ps) > R:
                    Ps = rng.sample(Ps, R)
                for P in Ps:
                    m = P.index(u) + 1
                    ex = exits(adj, P, m)
                    if not ex:
                        raise Fail('no exit')
                    for j in range(1, n):          # 0-based index of the target p_{j+1}
                        if j == m or P[j] not in adj[P[0]]:
                            continue
                        P2 = P[:j][::-1] + P[j:]
                        e2 = m if j < m else j - m
                        ex2 = exits(adj, P2, e2) if P2[e2 - 1] == u else exits_swapped(adj, P2, e2)
                        if not ex2:
                            raise Fail('no exit of P2')
                        for c1, E1 in ex.items():
                            for c2, E2 in ex2.items():
                                marks = {m, j}
                                if 0 < c1 < n: marks.add(c1)
                                if 0 < c2 < j: marks.add(j - c2)
                                elif j < c2 < n: marks.add(c2)
                                bs = sorted(marks); k = len(bs) + 1
                                pos = {b: i + 1 for i, b in enumerate(bs)}; pos[0] = 0; pos[n] = k
                                cw = pos[j]
                                c2i = 0 if c2 == 0 else (cw - pos[j - c2] if c2 < j else (cw if c2 == j else pos[c2]))
                                cls = (k, pos[m], cw, pos[c1], c2i)
                                if cls not in usedports: usedports[cls] = gbuild(*cls, None, dry=True)
                                used = usedports[cls]
                                bounds = [0] + bs + [n]; st = []
                                for t in range(k):
                                    ln = bounds[t + 1] - bounds[t]
                                    f = (t, 'F') in used; l = (t, 'L') in used
                                    if f and l: st.append('X' if ln == 1 else 'FL' if ln == 2 else 'FSL')
                                    elif f: st.append('F' if ln == 1 else 'FS')
                                    elif l: st.append('L' if ln == 1 else 'SL')
                                    else: st.append('S')
                                w = gbuild(*cls, tuple(st))
                                kl_one(adj, n, E1, E2, w, byworld[w])
                                tot['configs'] += 1
    return tot


def exits_swapped(adj, P, m):
    """exits of P with (ubar, vbar) = (P[m-1], P[m]) where P[m-1] = v; equals exits of the reversal, reversed"""
    n = len(P); a = P[m - 1]; b = P[m]; out = {}
    for c in range(0, n + 1):
        if c == m:
            continue
        if c < m:
            if P[c] in adj[b] and (c == 0 or P[c - 1] in adj[a]):
                out[c] = P[:c] + P[c:m][::-1] + P[m:]
        else:
            if P[c - 1] in adj[a] and (c == n or P[c] in adj[b]):
                out[c] = P[:m] + P[m:c][::-1] + P[c:]
    return out


def kl_one(adj, n, E1, E2, w, ch):
    for (A, B) in ((E1, E2), (E1[::-1], E2)):
        for r in models(w, adj, list(A), list(B)):
            zs = [conc(r, z) for z in ch]
            for z in zs:
                if not is_ham(adj, z, n):
                    raise Fail('root chain arrangement not a path')
            out = [zs[0]]
            for a, b in zip(zs, zs[1:]):
                if dist(a, b) > 3:
                    raise Fail('root step > 3')
                out += walk(adj, n, a, b)[1:]
            check_walk(adj, n, out, A, B)
            return
    raise Fail('configuration is not a model of its root world')


if __name__ == '__main__':
    mode = sys.argv[1]; R = int(sys.argv[2])
    rng = random.Random(1)
    if mode == 'pairs':
        g = 0; npair = 0
        for line in sys.stdin:
            n, adj = read_g6(line)
            if ORE:
                assert all(len(adj[x]) + len(adj[y]) >= n for x in range(n) for y in range(x + 1, n) if y not in adj[x])
            else:
                assert all(2 * len(a) >= n for a in adj)
            g += 1
            Ps = [list(p) for p in ham_paths(n, adj)]
            Xs = Ps if (R == 0 or len(Ps) <= R) else rng.sample(Ps, R)
            for X in Xs:
                for Xp in neighbours_upto3(adj, n, X, Ps):
                    ws = walk(adj, n, X, list(Xp))
                    check_walk(adj, n, ws, X, list(Xp))
                    npair += 1
        print('graphs %d, pairs at distance 2..3: %d, all replayed;' % (g, npair), STATS)
    else:
        tot = kl_mode(R, rng)
        print('Key Lemma configurations:', tot, 'all replayed;', STATS)
