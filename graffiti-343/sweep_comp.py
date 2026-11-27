#!/usr/bin/env python3
"""Literal WOWII 342/343/344 with A(complement of T), catalogue 332 (2 gamma_t <= n + isolates(<S>)),
Theorem B of REPORT.md (2 gamma_t <= n + c(<D2>) unless T = P_{4k+2}), and floor(n/2) <= A(T^c) <= A(T).
usage: sweep_comp.py NMIN NMAX"""
import sys
sys.argv_saved = sys.argv
from verify342 import layouts, parents, gamma_t_greedy, A000055

def annih(degs, m):
    s = 0; k = 0
    for x in sorted(degs):
        if s + x > m: break
        s += x; k += 1
    return k

def ncomp(par, inX):
    """components of induced subgraph on {v: inX[v]} of rooted tree"""
    return sum(1 for v in range(len(par)) if inX[v] and (v == 0 or not inX[par[v]]))

if __name__ == '__main__':
    NMIN, NMAX = int(sys.argv[1]), int(sys.argv[2])
    for n in range(max(3, NMIN), NMAX + 1):
        tot = 0; bad = {'342': [], '343': [], '344': [], '332': []}; worst343 = None; lt = 0; mind = 99; eqB = 0
        for lay in layouts(n):
            tot += 1
            par = parents(lay); g = gamma_t_greedy(par)
            deg = [1] * n; deg[0] = 0
            for v in range(1, n): deg[par[v]] += 1
            A = annih(deg, n - 1)
            Ac = annih([n - 1 - d for d in deg], (n - 1) * (n - 2) // 2)
            mind = min(mind, A - Ac)
            sup = [False] * n
            for v in range(1, n):
                if deg[v] == 1: sup[par[v]] = True
                elif deg[par[v]] == 1: sup[v] = True
            hasnb = [False] * n
            for v in range(1, n):
                if sup[v] and sup[par[v]]: hasnb[v] = hasnb[par[v]] = True
            iso = sum(1 for v in range(n) if sup[v] and not hasnb[v])
            if 2 * g > n + iso: bad['332'].append(lay)
            if g > Ac + (iso + 1) // 2: bad['342'].append(lay)
            SL = [sup[v] or deg[v] == 1 for v in range(n)]
            if g > Ac - 1 + ncomp(par, SL): bad['344'].append(lay)
            D2 = [d == 2 for d in deg]
            c2all = ncomp(par, D2)
            if max(deg) <= 2 and n % 4 == 2:
                assert 2 * g == n + c2all + 1, lay          # exceptional paths P_{4k+2}
            else:
                assert 2 * g <= n + c2all, ('THEOREM B FAILS', lay)
                if 2 * g == n + c2all: eqB += 1
            assert g <= n // 2 + (c2all + 1) // 2 and n // 2 <= Ac <= A, lay
            if any(D2):
                c2 = ncomp(par, D2)
                sl = Ac + (c2 + 1) // 2 - g
                if sl < 0: bad['343'].append(lay)
                if worst343 is None or sl < worst343[0]: worst343 = (sl, lay, g, Ac, c2)
        assert tot == A000055[n]
        print(f'n={n} trees={tot} TheoremB OK (equality {eqB}); min(A(T)-A(Tc))={mind} fails:', {k: len(v) for k, v in bad.items()},
              'min slack 343:', worst343, flush=True)
        for k, v in bad.items():
            for lay in v[:3]: print('   FAIL', k, lay, flush=True)
