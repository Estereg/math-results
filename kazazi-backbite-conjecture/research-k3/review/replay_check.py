#!/usr/bin/env python3
"""Independent replay of Theorem A + Theorem C as explicit backbite walks on concrete graphs (review task 4).

Imports nothing from proof/ or research-k3/ (only this review's safeload, thmA_check for the abstract
configuration + table parsing).  Semantics used at every node of a derivation: the concrete graph G with the
concrete pair (X, X') must be a MODEL of the node's world (an assignment of items to runs of X such that X, X'
are the concatenations, E are edges of G, NE are non-edges of G).  At a split we do not trust any case
enumeration: we search all children for one that G models; Lemma 1 (or 1') holds in G, so a sound split always
has one.  At a leaf the chain is instantiated, every arrangement must be a Hamiltonian path of G, every step
must have edge distance <= k, and every step is proved recursively; (L1) steps are turned into backbites by
the hand proof.  The final walk is re-checked move by move against Kazazi's definition (k >= 3, up to reversal).

usage: replay_check.py dirac|ore|weak  pairs|kl  NGRAPHS  SEED  [--cross]
       --cross: use the Dirac certificates on Ore graphs that are not Dirac (negative control: may fail)
"""
import sys, random, itertools, collections
sys.path.insert(0, '.')
import safeload
import thmA_check as TA

def nrm(a, b): return (a, b) if a < b else (b, a)

class ReplayFail(Exception): pass

# ------------------------------------------------------------------ graphs
def is_dirac(n, adj): return all(2 * len(adj[x]) >= n for x in range(n))
def is_ore(n, adj): return all(len(adj[x]) + len(adj[y]) >= n for x in range(n) for y in range(x + 1, n) if y not in adj[x])

def random_graph(n, rng, cond):
    adj = [set(range(n)) - {x} for x in range(n)]
    E = [(x, y) for x in range(n) for y in range(x + 1, n)]; rng.shuffle(E)
    stop = rng.random()           # sometimes stop early (denser graphs), sometimes go to a minimal graph
    for t, (x, y) in enumerate(E):
        if t > stop * len(E) * 1.5: break
        adj[x].discard(y); adj[y].discard(x)
        if not cond(n, adj): adj[x].add(y); adj[y].add(x)
    return adj

def random_hp(n, adj, rng, must=None):
    """random Hamiltonian path (randomised DFS); must = an edge the path has to use (or None)"""
    for _ in range(200):
        s = rng.randrange(n); path = [s]; seen = {s}
        def dfs():
            if len(path) == n:
                return must is None or any({a, b} == set(must) for a, b in zip(path, path[1:]))
            nb = list(adj[path[-1]] - seen); rng.shuffle(nb)
            for y in nb:
                path.append(y); seen.add(y)
                if dfs(): return True
                path.pop(); seen.discard(y)
            return False
        if dfs(): return path
    return None

def edges(p): return {frozenset(e) for e in zip(p, p[1:])}
def dist(a, b): return len(edges(a) - edges(b))
def is_hp(n, adj, p): return sorted(p) == list(range(n)) and all(b in adj[a] for a, b in zip(p, p[1:]))
def same(a, b): return list(a) == list(b) or list(a) == list(b)[::-1]

def is_backbite(adj, Z, Z2):
    n = len(Z)
    for zz in (list(Z), list(Z)[::-1]):
        for t in range(2, n):                         # 0-based target index t >= 2, i.e. k = t+1 >= 3
            if zz[t] in adj[zz[0]] and same(zz[:t][::-1] + zz[t:], Z2): return True
    return False

# ------------------------------------------------------------------ models
def models(world, adj, X, Xp):
    """assignment (list of vertex runs per item) under which (G, X, Xp) is a model of world, or None"""
    kinds, wXp, E, NE = world
    n = len(X); k = len(kinds)
    for XX in (list(X), list(X)[::-1]):
        runs = [None] * k
        def rec(i, pos):
            if i == k:
                if pos != n: return None
                return check()
            if kinds[i] == 'v':
                if pos >= n: return None
                runs[i] = [XX[pos]]; return rec(i + 1, pos + 1)
            rest_min = sum(1 for t in range(i + 1, k))
            for L in range(1, n - pos - rest_min + 1):
                runs[i] = XX[pos:pos + L]
                r = rec(i + 1, pos + L)
                if r: return r
            return None
        def check():
            seq = []
            for (i, d) in wXp: seq += runs[i] if (d == 1 or kinds[i] == 'v') else runs[i][::-1]
            if not same(seq, Xp): return None
            for a, b in E:
                if runs[b][0] not in adj[runs[a][0]]: return None
            for a, b in NE:
                if runs[b][0] in adj[runs[a][0]]: return None
            return [list(r) for r in runs], (XX is not X and XX != list(X))
        r = rec(0, 0)
        if r: return r
    return None

def inst(kinds, arr, runs):
    out = []
    for (i, d) in arr: out += runs[i] if (d == 1 or kinds[i] == 'v') else runs[i][::-1]
    return out

# ------------------------------------------------------------------ proofs as walks
class Prover:
    def __init__(self, certs, stats):
        self.certs = certs; self.st = stats       # certs[k] = list of root trees for (L_k)
    def L1(self, adj, X, Xp):
        n = len(X)
        f = [s for s in range(n - 1) if frozenset((X[s], X[s + 1])) not in edges(Xp)]
        assert len(f) == 1; s = f[0]; A, B = X[:s + 1], X[s + 1:]
        if same(A[::-1] + B, Xp): return [X, A[::-1] + B]
        if same(A + B[::-1], Xp): return [X, A + B[::-1]]
        if same(B + A, Xp):
            walk = [X]; cur = list(X)
            for _ in range(len(A)): cur = cur[1:] + cur[:1]; walk.append(cur)
            return walk
        raise ReplayFail('L1 shape')
    def prove(self, adj, X, Xp, level):
        d = dist(X, Xp)
        if d == 0: return [X]
        if d > level: raise ReplayFail('distance %d above level %d' % (d, level))
        if d == 1: self.st['L1'] += 1; return self.L1(adj, X, Xp)
        self.st['L%d' % d] += 1
        for (A, B, flip) in ((X, Xp, False), (Xp, X, True)):
            for root in self.certs[d]:
                m = models(root[1], adj, A, B)
                if m:
                    w = self.descend(root, adj, A, B, m, d)
                    if w[0] != list(A): w = [list(reversed(z)) for z in w] if same(w[0], A) else w
                    return w[::-1] if flip else w
        raise ReplayFail('no certified pure world is modelled by the pair (pure cover fails)')
    def descend(self, t, adj, A, B, m, d):
        while t[0] == 'go':
            self.st['splits'] += 1
            for _, ch in t[5]:
                mm = models(ch[1], adj, A, B)
                if mm: t, m = ch, mm; break
            else:
                raise ReplayFail('split with no modelled child: world %s Y=%s c=%s c2=%s' % (t[1], t[2], t[3], t[4]))
        runs = m[0]; kinds = t[1][0]
        chain = [inst(kinds, z, runs) for z in t[2]]
        if not (same(chain[0], A) and same(chain[-1], B)): raise ReplayFail('leaf chain ends')
        n = len(A)
        for z in chain:
            if not is_hp(n, adj, z): raise ReplayFail('leaf arrangement is not a Hamiltonian path')
        walk = [list(A)]
        for z1, z2 in zip(chain, chain[1:]):
            if dist(z1, z2) > d - 1: raise ReplayFail('leaf step too long')
            sub = self.prove(adj, z1, z2, d - 1)
            if not same(sub[0], walk[-1]): raise ReplayFail('walk does not chain')
            walk += sub[1:]
        return walk

def check_walk(adj, walk, X, Xp, st):
    if not (same(walk[0], X) and same(walk[-1], Xp)): raise ReplayFail('walk ends')
    for a, b in zip(walk, walk[1:]):
        if same(a, b): continue
        if not is_backbite(adj, a, b): raise ReplayFail('illegal move %s -> %s' % (a, b))
        st['backbites'] += 1

# ------------------------------------------------------------------ instance generators
def pairs_at(adj, n, X, k, rng, cap):
    out = []
    for cuts in itertools.combinations(range(n - 1), k):
        bl = []; s = 0
        for c in cuts: bl.append(X[s:c + 1]); s = c + 1
        bl.append(X[s:])
        for perm in itertools.permutations(range(k + 1)):
            for sg in itertools.product((0, 1), repeat=k + 1):
                Z = []
                for b, g in zip(perm, sg): Z += bl[b][::-1] if g else bl[b]
                if is_hp(n, adj, Z) and dist(X, Z) == k: out.append(Z)
    uniq = {}
    for Z in out: uniq[tuple(min(Z, Z[::-1]))] = Z
    out = list(uniq.values()); rng.shuffle(out)
    return out[:cap]

def kl_instances(adj, n, rng, cap):
    """random Key-Lemma configurations of G: non-edge uv, P in J=G+uv through uv, j, all exit pairs (c1, c2)"""
    non = [(x, y) for x in range(n) for y in range(x + 1, n) if y not in adj[x]]
    if not non: return []
    u, v = rng.choice(non)
    J = [set(s) for s in adj]; J[u].add(v); J[v].add(u)
    P = random_hp(n, J, rng, must=(u, v))
    if P is None: return []
    if P.index(u) > P.index(v): P = P[::-1]
    if P.index(v) != P.index(u) + 1: u, v = v, u; P = P[::-1]   # make u = p_m, v = p_{m+1}
    m = P.index(u) + 1
    pos = lambda q: P[q - 1]
    out = []
    js = [j for j in range(2, n + 1) if j != m + 1 and pos(j) in adj[pos(1)]]
    rng.shuffle(js)
    for j in js[:2]:
        for c1 in range(n + 1):
            for c2 in range(n + 1):
                C = TA.config(n, m, j, c1, c2)
                if C is None or C == 'impossible': continue
                if all(pos(b) in adj[pos(a)] for (a, b) in map(tuple, C['H'])):
                    out.append((P, m, j, c1, c2, C))
    rng.shuffle(out)
    return out[:cap]

if __name__ == '__main__':
    cls_, mode, NG, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    cross = '--cross' in sys.argv
    ore = cls_ == 'ore'
    sfx = '_ore' if (ore and not cross) else ''
    certs = {k: [r[3] for r in safeload.load('../out_pure_L%d%s.pkl' % (k, sfx))] for k in (2, 3)}
    plain, refined = TA.parse_table(TA.TABLE)
    rng = random.Random(SEED)
    st = collections.Counter()
    pv = Prover(certs, st)
    cond = is_ore if ore else is_dirac
    if cls_ == 'weak':      # negative control: min degree >= n/2 - 2, Dirac certificates; Lemma 1 can fail here
        cond = lambda n, adj: all(len(adj[x]) >= max(2, (n + 1) // 2 - 2) for x in range(n))
    for gi in range(NG):
        n = rng.randint(5, 10)
        adj = random_graph(n, rng, cond)
        if cross and is_dirac(n, adj): continue
        if cls_ == 'weak' and is_ore(n, adj): continue
        assert cond(n, adj)
        st['graphs'] += 1; st['n=%d' % n] += 1
        try:
            if mode == 'pairs':
                for _ in range(3):
                    X = random_hp(n, adj, rng)
                    if X is None: break
                    for k in (2, 3):
                        for Z in pairs_at(adj, n, X, k, rng, 6):
                            w = pv.prove(adj, X, Z, 3); check_walk(adj, w, X, Z, st); st['pairs'] += 1
            else:
                for (P, m, j, c1, c2, C) in kl_instances(adj, n, rng, 12):
                    mp = lambda seq: [P[q - 1] for q in seq]
                    X, Xp = mp(C['X']), mp(C['Xp'])
                    assert is_hp(n, adj, X) and is_hp(n, adj, Xp)
                    cl, pieces, lens = TA.classify(n, m, j, c1, c2)
                    if cl in plain: arrs, units = plain[cl][2], pieces
                    else:
                        sub = refined[cl][1]; cw = cl[2]
                        if lens[cw] == 1: arrs, units = sub['one'], pieces
                        else: arrs, units = sub['more'], pieces[:cw] + [pieces[cw][:1], pieces[cw][1:]] + pieces[cw + 1:]
                    chain = [mp(TA.inst(a, units)) for a in arrs]
                    if not (same(chain[0], X) and same(chain[-1], Xp)): raise ReplayFail('KL chain ends')
                    walk = [X]
                    for z1, z2 in zip(chain, chain[1:]):
                        if not is_hp(n, adj, z2) or dist(z1, z2) > 3: raise ReplayFail('KL chain step')
                        sub_ = pv.prove(adj, z1, z2, 3)
                        if not same(sub_[0], walk[-1]): raise ReplayFail('KL walk')
                        walk += sub_[1:]
                    check_walk(adj, walk, X, Xp, st); st['kl'] += 1
        except ReplayFail as e:
            st['FAIL'] += 1
            if st['FAIL'] <= 3: print('FAIL n=%d' % n, e, flush=True)
    print(cls_, mode, 'cross' if cross else '', 'seed', SEED, dict(sorted(st.items())), flush=True)
