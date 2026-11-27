#!/usr/bin/env python3
"""Certificates for the local lemmas, and a SEMANTIC replay checker.

export(P, w): turns the proof found by Prover2 into an explicit tree:
   ('goal', world, chainX, chainXp)        chains of symbolic paths X -> ... -> Z  and  X' -> ... -> Z
   ('go', world, Y, c, c2, [(desc, childtree), ...])

replay(tree, model): replays a proof tree on a CONCRETE graph (model), independently of the symbolic machinery:
   - a model of a world = concrete graph (adjacency sets) with min degree >= n/2, plus an assignment of the items of X
     to consecutive runs of a concrete Hamiltonian path, such that all known edges / non-edges hold and X' is a path;
   - at a goal node every step of both chains is checked to be a genuine backbite of the concrete graph
     (or a rotation of a concrete Hamiltonian cycle, itself a sequence of backbites);
   - at a (GO) node the concrete ordering Y and the concrete vertices c, c' are computed, and we check that the
     concrete instance is a model of at least one child world (this is exactly the exhaustiveness of the case split);
     the replay then continues in ALL matching children.
"""
import sys, random
from itertools import combinations
import prover
from prover import reach, goal
from prover2 import Prover2

def trace(par, c):
    out = [c]
    while par[c] is not None:
        c = par[c][0]; out.append(c)
    return list(reversed(out))

def export(P, w, memo=None):
    if memo is None: memo = {}
    if w in memo: return memo[w]
    pr = P.proofs[w]
    kinds, Xp, E, NE = w
    if pr[0] == 'goal':
        ok, r1, r2 = goal(w, P.cap)
        assert ok
        if r2 is None:
            if prover.NORMALIZE: Xp = tuple((i, d if kinds[i] == 's' else 1) for (i, d) in Xp)
            c = prover.cpath(Xp); t = ('goal', w, trace(r1, c), [c])
        else:
            c = min(set(r1) & set(r2), key=lambda c: len(trace(r1, c)) + len(trace(r2, c)))
            t = ('goal', w, trace(r1, c), trace(r2, c))
    else:
        _, Y, c, c2, ch = pr
        t = ('go', w, Y, c, c2, [(d, export(P, cw, memo)) for (d, cw) in ch])
    memo[w] = t
    return t

def tree_stats(t, seen=None):
    """(number of distinct nodes, depth)"""
    if seen is None: seen = set()
    if id(t) in seen: return 0, 0
    seen.add(id(t))
    if t[0] == 'goal': return 1, 0
    n = 1; d = 0
    for _, ch in t[5]:
        a, b = tree_stats(ch, seen); n += a; d = max(d, b)
    return n, d + 1

# ---------------------------------------------------------------- concrete replay
class Model:
    def __init__(self, adj, runs):
        self.adj = adj          # list of sets
        self.runs = runs        # item label -> list of concrete vertices in + orientation
    def conc(self, path):
        out = []
        for (i, d) in path:
            r = self.runs[i]
            out += r if d == 1 else r[::-1]
        return out

def is_backbite(adj, p, q):
    """q obtained from p by one backbite (paths as vertex lists, up to reversal)"""
    n = len(p)
    for pp in (p, p[::-1]):
        for qq in (q, q[::-1]):
            # backbite at left end of pp to pp[k]: result pp[k-1::-1] + pp[k:]
            for k in range(2, n):
                if pp[k] in adj[pp[0]] and qq == pp[k - 1::-1] + pp[k:]:
                    return True
    return False

def same_cycle(adj, p, q):
    """p, q are both obtained from one Hamiltonian cycle by deleting an edge (so related by rotations = backbites)"""
    n = len(p)
    if p[-1] not in adj[p[0]]: return False
    for qq in (q, q[::-1]):
        j = p.index(qq[0])
        if p[j:] + p[:j] == qq: return True
    return False

def check_chain(adj, model, chain):
    for s, t in zip(chain, chain[1:]):
        p, q = model.conc(s), model.conc(t)
        if p == q or p == q[::-1]: continue       # a "backbite" that reverses a single vertex
        if not (is_backbite(adj, p, q) or same_cycle(adj, p, q)):
            return False
    return True

def is_path(adj, p):
    return all(p[i + 1] in adj[p[i]] for i in range(len(p) - 1))

def match_models(world, adj, Xconc, Xpconc):
    """all assignments making (adj, Xconc) a model of `world` with X' = Xpconc (up to reversal)"""
    kinds, Xp, E, NE = world
    k = len(kinds); n = len(Xconc)
    segs = [i for i in range(k) if kinds[i] == 's']
    nv = k - len(segs)
    extra = n - k          # extra vertices to distribute among segments
    res = []
    if extra < 0 or (not segs and extra != 0): return res
    def gen(si, left):
        if si == len(segs) - 1:
            yield [left]; return
        for x in range(left + 1):
            for rest in gen(si + 1, left - x): yield [x] + rest
    for dist in (gen(0, extra) if segs else [[]]):
        runs = {}; pos = 0; si = 0
        for i in range(k):
            ln = 1
            if kinds[i] == 's': ln = 1 + dist[si]; si += 1
            runs[i] = Xconc[pos:pos + ln]; pos += ln
        ok = True
        for (a, b) in E:
            if runs[b][0] not in adj[runs[a][0]]: ok = False; break
        if not ok: continue
        for (a, b) in NE:
            if runs[b][0] in adj[runs[a][0]]: ok = False; break
        if not ok: continue
        m = Model(adj, runs)
        xp = m.conc(Xp)
        if xp == Xpconc or xp == Xpconc[::-1]: res.append(m)
    return res

class ReplayError(Exception): pass

ORE = False    # True when replaying certs_ore/: Lemma 1 is only claimed for non-adjacent c != c'

def replay(t, model, Xconc, Xpconc, stats):
    adj = model.adj
    kind = t[0]; w = t[1]
    kinds, Xp, E, NE = w
    n = len(Xconc)
    if kind == 'goal':
        cX, cXp = t[2], t[3]
        X = tuple((i, 1) for i in range(len(kinds)))
        if prover.KINDS is not kinds: prover.KINDS = kinds
        a = model.conc(cX[0]); b = model.conc(cXp[0])
        if not (a == Xconc or a == Xconc[::-1]): raise ReplayError('chain does not start at X')
        if not (b == Xpconc or b == Xpconc[::-1]): raise ReplayError('chain does not start at Xp')
        za = model.conc(cX[-1]); zb = model.conc(cXp[-1])
        if not (za == zb or za == zb[::-1]): raise ReplayError('chains do not meet')
        if not check_chain(adj, model, cX) or not check_chain(adj, model, cXp): raise ReplayError('illegal move')
        stats['goal'] += 1
        return
    _, _, Y, c, c2, children = t
    Yc = model.conc(Y)
    if sorted(Yc) != list(range(n)): raise ReplayError('Y is not an ordering')
    cv = Yc[0] if c == 'A' else model.runs[c][0]
    c2v = Yc[-1] if c2 == 'B' else model.runs[c2][0]
    # (GO) must hold in the concrete graph
    holds = (cv != Yc[0] and Yc[0] in adj[cv]) or (c2v != Yc[-1] and Yc[-1] in adj[c2v]) or any(Yc[i + 1] in adj[cv] and Yc[i] in adj[c2v] for i in range(n - 1))
    if not holds and not (ORE and cv != c2v and c2v in adj[cv]): raise ReplayError('(GO) fails in the concrete graph?!')
    matched = 0
    for desc, ch in children:
        ms = match_models(ch[1], adj, Xconc, Xpconc)
        if ms:
            matched += 1
            replay(ch, ms[0], Xconc, Xpconc, stats)
    if not matched: raise ReplayError('no child world is satisfied: case split not exhaustive at ' + str(w))
    stats['go'] += 1

def random_model(world, rng, maxseg=3, tries=200):
    kinds, Xp, E, NE = world
    k = len(kinds)
    for _ in range(tries):
        runs = {}; pos = 0
        for i in range(k):
            ln = 1 if kinds[i] == 'v' else rng.randint(1, maxseg)
            runs[i] = list(range(pos, pos + ln)); pos += ln
        n = pos
        adj = [set() for _ in range(n)]
        m = Model(adj, runs)
        def add(a, b):
            adj[a].add(b); adj[b].add(a)
        Xc = list(range(n)); Xpc = m.conc(Xp)
        forb = set()
        for (a, b) in NE:
            x, y = runs[a][0], runs[b][0]; forb.add((min(x, y), max(x, y)))
        bad = False
        req = [(Xc[i], Xc[i + 1]) for i in range(n - 1)] + [(Xpc[i], Xpc[i + 1]) for i in range(n - 1)] + [(runs[a][0], runs[b][0]) for (a, b) in E]
        for (x, y) in req:
            if (min(x, y), max(x, y)) in forb: bad = True
            add(x, y)
        if bad: continue
        p = rng.choice([0.0, 0.1, 0.3, 0.5])
        for x, y in combinations(range(n), 2):
            if (x, y) not in forb and rng.random() < p: add(x, y)
        # enforce min degree >= n/2 with as few extra edges as possible
        order = list(range(n)); ok = True
        for x in order:
            cand = [y for y in range(n) if y != x and y not in adj[x] and (min(x, y), max(x, y)) not in forb]
            rng.shuffle(cand)
            while 2 * len(adj[x]) < n:
                if not cand: ok = False; break
                add(x, cand.pop())
            if not ok: break
        if not ok: continue
        return m, Xc, Xpc
    return None

def replay_random(t, rng, trials=20, maxseg=3):
    stats = {'goal': 0, 'go': 0, 'models': 0}
    for _ in range(trials):
        rm = random_model(t[1], rng, maxseg)
        if rm is None: continue
        m, Xc, Xpc = rm
        stats['models'] += 1
        replay(t, m, Xc, Xpc, stats)
    return stats

# ---------------------------------------------------------------- exhaustiveness check of one (GO) split
def split_check(t, lengths=(1, 2, 4), rng=None, maxskel=None):
    """Independent check that the case split at the (GO) node t is exhaustive.
    For every assignment of lengths to the segments of the parent world we build the MINIMAL concrete graph
    (only the edges the parent world knows about), and for every possible witness of (GO)
        alpha: c ~ y_1      beta: c' ~ y_n      i: c ~ y_{i+1} and c' ~ y_i
    we add the witness edges and require that the concrete instance is a model of at least one child world.
    (A child may assume the non-edges c !~ y_1, c' !~ y_n: in a general model where one of them fails the
     alpha / beta child applies.)  Returns the number of (skeleton, witness) pairs checked."""
    from itertools import product as iproduct
    assert t[0] == 'go'
    _, w, Y, c, c2, children = t
    kinds, Xp, E, NE = w
    k = len(kinds)
    segs = [i for i in range(k) if kinds[i] == 's']
    skels = list(iproduct(lengths, repeat=len(segs)))
    if maxskel is not None and len(skels) > maxskel:
        skels = rng.sample(skels, maxskel)
    checked = 0
    for ls in skels:
        runs = {}; pos = 0; si = 0
        for i in range(k):
            ln = 1
            if kinds[i] == 's': ln = ls[si]; si += 1
            runs[i] = list(range(pos, pos + ln)); pos += ln
        n = pos
        base = [set() for _ in range(n)]
        m = Model(base, runs)
        Xc = list(range(n)); Xpc = m.conc(Xp); Yc = m.conc(Y)
        assert sorted(Yc) == Xc and sorted(Xpc) == Xc
        def add(adj, a, b):
            adj[a].add(b); adj[b].add(a)
        for seq in (Xc, Xpc):
            for i in range(n - 1): add(base, seq[i], seq[i + 1])
        for (a, b) in E: add(base, runs[a][0], runs[b][0])
        forb = [(runs[a][0], runs[b][0]) for (a, b) in NE]
        cv = Yc[0] if c == 'A' else runs[c][0]
        c2v = Yc[-1] if c2 == 'B' else runs[c2][0]
        wits = []
        if cv != Yc[0]: wits.append(('alpha', [(cv, Yc[0])]))
        if c2v != Yc[-1]: wits.append(('beta', [(c2v, Yc[-1])]))
        for i in range(n - 1):
            if cv == Yc[i + 1] or c2v == Yc[i]: continue
            wits.append((i, [(cv, Yc[i + 1]), (c2v, Yc[i])]))
        for name, es in wits:
            adj = [set(s) for s in base]
            for (a, b) in es: add(adj, a, b)
            if any(b in adj[a] for (a, b) in forb): continue      # this witness is impossible in the parent world
            checked += 1
            if not any(match_models(ch[1], adj, Xc, Xpc) for (_, ch) in children):
                raise ReplayError('split not exhaustive: world %s  Y=%s c=%s c2=%s lengths=%s witness=%s' % (w, Y, c, c2, ls, name))
    return checked

def check_tree(t, rng, lengths=(1, 2, 4), maxskel=40, seen=None, stats=None):
    """split_check at every (GO) node of the tree"""
    if seen is None: seen = set()
    if stats is None: stats = {'splits': 0, 'witnesses': 0}
    if id(t) in seen or t[0] == 'goal': return stats
    seen.add(id(t))
    stats['witnesses'] += split_check(t, lengths, rng, maxskel); stats['splits'] += 1
    for _, ch in t[5]: check_tree(ch, rng, lengths, maxskel, seen, stats)
    return stats
