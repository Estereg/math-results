import sys
from verify342 import layouts, parents, gamma_t_greedy
from sweep_comp import ncomp
from collections import Counter
for n in range(3, int(sys.argv[1]) + 1):
    cnt = Counter(); ex = {}
    for lay in layouts(n):
        par = parents(lay); g = gamma_t_greedy(par)
        deg = [1] * n; deg[0] = 0
        for v in range(1, n): deg[par[v]] += 1
        c2 = ncomp(par, [d == 2 for d in deg])
        phi = n + c2 - 2 * g
        key = (phi, c2 % 2)
        cnt[key] += 1
        if phi <= 0: ex.setdefault(key, []).append((lay, c2, g))
        assert g <= n // 2 + (c2 + 1) // 2, lay
    print(n, 'phi/c2 parity counts (phi<=1):', sorted((k, v) for k, v in cnt.items() if k[0] <= 1))
    for k in sorted(ex):
        if k[0] < 0 or (n % 2 == 1): print('    ', k, ex[k][:4])
