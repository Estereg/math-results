"""Referee's independent implementation for A400778 (pure Python, no numpy).

Three independent counters:
 (1) brute force: union-find on the 4nk diagonal segments (from the definition);
 (2) brute force: spanning subgraphs of the grid graph whose reduced Laplacian is
     nonsingular over GF(2) (odd number of spanning trees) -- a different characterisation;
 (3) cell-by-cell frontier DP with pairing states (column transfer operator applied to
     dict vectors), used for the Krylov certificate.
"""
import sys, itertools
from fractions import Fraction

# ---------------------------------------------------------------- (1) brute force
def brute_uf(n, k):
    # segment ids: 4*(r*k+c)+s ; s: 0=W-N, 1=N-E, 2=E-S, 3=S-W
    sides = []  # interior sides: ('V', r, c) between (r,c),(r,c+1); ('H', r, c) between (r,c),(r+1,c)
    for r in range(n):
        for c in range(k - 1):
            sides.append(('V', r, c))
    for r in range(n - 1):
        for c in range(k):
            sides.append(('H', r, c))
    sid = lambda r, c, s: 4 * (r * k + c) + s
    # border joins (always)
    base = []
    for r in range(n):
        base.append((sid(r, 0, 3), sid(r, 0, 0)))          # W side: S-W with W-N
        base.append((sid(r, k - 1, 1), sid(r, k - 1, 2)))  # E side: N-E with E-S
    for c in range(k):
        base.append((sid(0, c, 0), sid(0, c, 1)))          # N side
        base.append((sid(n - 1, c, 2), sid(n - 1, c, 3)))  # S side
    opts = []
    for (t, r, c) in sides:
        if t == 'V':  # A=(r,c) east side, B=(r,c+1) west side
            mir = [(sid(r, c, 1), sid(r, c, 2)), (sid(r, c + 1, 3), sid(r, c + 1, 0))]
            thru = [(sid(r, c, 1), sid(r, c + 1, 3)), (sid(r, c, 2), sid(r, c + 1, 0))]
        else:         # upper U=(r,c) south side, lower Lw=(r+1,c) north side
            mir = [(sid(r, c, 2), sid(r, c, 3)), (sid(r + 1, c, 0), sid(r + 1, c, 1))]
            thru = [(sid(r + 1, c, 0), sid(r, c, 2)), (sid(r + 1, c, 1), sid(r, c, 3))]
        opts.append((mir, thru))
    N = 4 * n * k
    cnt = 0
    m = len(sides)
    for mask in range(1 << m):
        p = list(range(N))
        def find(x):
            while p[x] != x:
                p[x] = p[p[x]]
                x = p[x]
            return x
        comps = N
        for a, b in base:
            a, b = find(a), find(b)
            if a != b:
                p[a] = b; comps -= 1
        for i in range(m):
            for a, b in opts[i][(mask >> i) & 1]:
                a, b = find(a), find(b)
                if a != b:
                    p[a] = b; comps -= 1
        if comps == 1:
            cnt += 1
    return cnt

# ---------------------------------------------------------------- (2) GF(2) Laplacian
def brute_gf2(n, k):
    V = n * k
    edges = []
    for r in range(n):
        for c in range(k):
            if c + 1 < k: edges.append((r * k + c, r * k + c + 1))
            if r + 1 < n: edges.append((r * k + c, (r + 1) * k + c))
    m = len(edges)
    cnt = 0
    for mask in range(1 << m):          # bit set = edge PRESENT (no mirror)
        rows = [0] * V
        for i in range(m):
            if (mask >> i) & 1:
                a, b = edges[i]
                rows[a] ^= (1 << a) | (1 << b)
                rows[b] ^= (1 << a) | (1 << b)
        # delete vertex V-1
        full = (1 << (V - 1)) - 1
        rows = [x & full for x in rows[:V - 1]]
        rank = 0
        for bit in range(V - 1):
            piv = None
            for j in range(rank, V - 1):
                if (rows[j] >> bit) & 1:
                    piv = j; break
            if piv is None: break
            rows[rank], rows[piv] = rows[piv], rows[rank]
            for j in range(V - 1):
                if j != rank and (rows[j] >> bit) & 1:
                    rows[j] ^= rows[rank]
            rank += 1
        if rank == V - 1:
            cnt += 1
    return cnt

# ---------------------------------------------------------------- (3) frontier DP
# slots 0..2n-1: E-ends of row i: slot 2i = end of N-E segment, 2i+1 = end of E-S segment
# slots 2n, 2n+1: S-ends of the cell just placed above: 2n = end of E-S, 2n+1 = end of S-W
# state = tuple partner[slot] (or -1). Temp labels for new cell: 2n+2.. 2n+9
class DP:
    def __init__(self, n):
        self.n = n
        self.cache = {}

    def cell(self, state, r, first_col):
        """Return list of successor states (with multiplicity) after adding cell in row r."""
        key = (state, r, first_col)
        res = self.cache.get(key)
        if res is not None:
            return res
        n = self.n
        B = 2 * n + 2
        Wn, Ws, Nw, Ne, En, Es, Se, Sw = range(B, B + 8)
        oEn, oEs = 2 * r, 2 * r + 1
        uSe, uSw = 2 * n, 2 * n + 1
        wopts = [[(Wn, Ws)]] if first_col else [[(Wn, Ws), (oEn, oEs)], [(oEn, Ws), (oEs, Wn)]]
        nopts = [[(Nw, Ne)]] if r == 0 else [[(Nw, Ne), (uSe, uSw)], [(Nw, uSe), (Ne, uSw)]]
        res = []
        for wo in wopts:
            for no in nopts:
                p = list(state) + [-1] * 8
                p[Wn], p[Nw] = Nw, Wn
                p[Ne], p[En] = En, Ne
                p[Es], p[Se] = Se, Es
                p[Sw], p[Ws] = Ws, Sw
                joins = wo + no
                if r == n - 1:
                    joins = joins + [(Se, Sw)]
                ok = True
                for x, y in joins:
                    px, py = p[x], p[y]
                    assert px >= 0 and py >= 0
                    if px == y:          # a loop closes while the new E-ends are still open
                        ok = False; break
                    p[px], p[py] = py, px
                    p[x] = p[y] = -1
                if not ok:
                    continue
                # relabel: En->2r, Es->2r+1, Se->2n, Sw->2n+1
                ren = {En: 2 * r, Es: 2 * r + 1, Se: 2 * n, Sw: 2 * n + 1}
                q = [-1] * B
                for s in range(B + 8):
                    t = p[s]
                    if t >= 0:
                        q[ren.get(s, s)] = ren.get(t, t)
                res.append(tuple(q))
        self.cache[key] = res
        return res

    def column(self, vec, first_col=False):
        n = self.n
        if first_col:
            vec = {tuple([-1] * (2 * n + 2)): 1}
        for r in range(n):
            new = {}
            for st, v in vec.items():
                for t in self.cell(st, r, first_col):
                    new[t] = new.get(t, 0) + v
            vec = new
        return vec

    def close(self, vec):
        """u . vec : join the two E-ends of every row; count states giving exactly one loop."""
        n = self.n
        tot = 0
        for st, v in vec.items():
            p = list(st)
            loops = 0
            for i in range(n):
                x, y = 2 * i, 2 * i + 1
                px, py = p[x], p[y]
                if px == y:
                    loops += 1
                else:
                    p[px], p[py] = py, px
                p[x] = p[y] = -1
            if loops == 1:
                tot += v
        return tot

def rows_T(n, K):
    """T(n,1..K) and Krylov vectors w_0..w_{K-1}"""
    dp = DP(n)
    w = dp.column(None, True)
    ws, T = [], []
    for k in range(1, K + 1):
        ws.append(w)
        T.append(dp.close(w))
        if k < K:
            w = dp.column(w)
    return T, ws

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'brute':
        for (n, k) in [(1,1),(1,3),(2,2),(2,3),(3,2),(2,4),(3,3),(2,5),(3,4),(4,3),(2,6),(5,2),(3,5),(5,3)]:
            a = brute_uf(n, k)
            b = brute_gf2(n, k) if 2*n*k-n-k <= 17 else None
            t = rows_T(n, k)[0][-1]
            print(n, k, 'uf', a, 'gf2', b, 'dp', t, flush=True)
    elif mode == 'brute44':
        print('4x4 uf', brute_uf(4, 4), flush=True)
