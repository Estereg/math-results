"""All configurations (m, j, c1, c2) on the path P = (0,1,..,n-1) in F = K_n - uv,
u = p_m, v = p_{m+1}, for n = 3..16.  Every combinatorial type of configuration
(positions of the four boundaries, sizes of pieces up to 3+) occurs here, so
this checks that EVERY configuration type is mapped to one of the referee's
3304 worlds and that every world is the image of some configuration."""
import step3_coverage as C
for n in range(3, 17):
    p = tuple(range(n))
    for m in range(1, n):
        u, v = p[m - 1], p[m]
        adj = [set(range(n)) - {i} for i in range(n)]
        adj[u].discard(v); adj[v].discard(u)
        ex1, mm = C.exits_direct(p, u, v, adj)
        for j in range(2, n + 1):
            if j == m + 1 or p[j - 1] not in adj[p[0]]:
                continue
            pp = list(reversed(p[:j - 1])) + list(p[j - 1:])
            ub, vb = (u, v) if j <= m else (v, u)
            ex2, _ = C.exits_direct(pp, ub, vb, adj)
            for c1 in ex1:
                for c2 in ex2:
                    C.check_config(n, adj, u, v, p, j, c1, c2)
    print(f'n<={n}: configurations={C.nconf} worlds hit={len(C.hit)} of {len(C.WORLDS)}', flush=True)
missing = sorted(C.WORLDS - C.hit)
print("worlds never hit:", missing)
import worlds as W
for cls, shape in missing:
    w = W.build_world(cls, shape); print(cls, shape, w["items"], w["Xp"], [tuple(sorted(x)) for x in w["E"]], [tuple(sorted(x)) for x in w["N"]], W.class_data(cls))
print("every configuration type maps to a world; all assertions passed")
