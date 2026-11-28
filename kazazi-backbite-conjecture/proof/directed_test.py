#!/usr/bin/env python3
"""Directed end-to-end test: for EVERY lemma class and EVERY shape, concrete instances are built directly from the
definitions of §2/§3 of the report (not from gen_lemmas.build): piece lengths according to the shape, the path P,
the edges forced by "p_1 ~ p_j", "c1 is an exit index of P", "c2 is an exit index of P'", then random extra edges and
completion to min degree >= n/2 (never adding uv).  Then, exactly as in coverage_test.py:
  class/shape recomputed from the positions == the class/shape we started from;
  the instance is a model of the stored root world with X = E1, X' = E2;  the certificate is replayed.
Shapes for which the forced edges would contain uv (or a loop) must be exactly the shapes rejected by gen_lemmas.build.
usage: directed_test.py [instances per shape] [seed]"""
import sys, random
from itertools import combinations
from gen_lemmas import classes, variants, build, Impossible
from cert import match_models, replay
from coverage_test import exits_given, cert_for

def main(per, seed):
    rng = random.Random(seed)
    cl = classes()
    stats = {'shapes': 0, 'impossible': 0, 'instances': 0, 'go': 0, 'goal': 0, 'retries': 0}
    worlds = set()
    for ci, cls in enumerate(cl):
        k, e, cw, c1, c2 = cls
        used = build(*cls, None, dry=True)
        store = cert_for(ci)
        for st in variants(cls):
            try: w = build(*cls, st)
            except Impossible: w = None
            done = 0; tries = 0; forced_bad = False
            while done < per and tries < 60:
                tries += 1
                lens = []
                for s_ in st:
                    lens.append({'X': 1, 'F': 1, 'L': 1, 'FL': 2}.get(s_) or ({'FS': 1, 'SL': 1, 'FSL': 2, 'S': 0}[s_] + rng.randint(1, 3)))
                n = sum(lens); b = [0]
                for L in lens: b.append(b[-1] + L)
                P = list(range(n)); rng.shuffle(P)
                m = b[e]; j = b[cw]; u, v = P[m - 1], P[m]
                P2 = P[:j][::-1] + P[j:]
                # boundaries of P' in vertices
                lens2 = lens[:cw][::-1] + lens[cw:]; b2 = [0]
                for L in lens2: b2.append(b2[-1] + L)
                e2 = m if j < m else j - m
                assert b2[e if cw < e else cw - e] == e2
                cc1 = b[c1]; cc2 = b2[c2]
                req = [(P[i], P[i + 1]) for i in range(n - 1) if i != m - 1] + [(P[0], P[j])]
                def exit_req(Q, ep, c):
                    uu, vv = Q[ep - 1], Q[ep]; r = []
                    if c < ep:
                        r.append((vv, Q[c]))
                        if c > 0: r.append((uu, Q[c - 1]))
                    else:
                        r.append((uu, Q[c - 1]))
                        if c < len(Q): r.append((vv, Q[c]))
                    return r
                req += exit_req(P, m, cc1) + exit_req(P2, e2, cc2)
                if any(x == y or {x, y} == {u, v} for (x, y) in req):
                    forced_bad = True; break
                adj = [set() for _ in range(n)]
                def add(x, y): adj[x].add(y); adj[y].add(x)
                for (x, y) in req: add(x, y)
                p = rng.choice([0, 0, 0.15, 0.4])
                for x, y in combinations(range(n), 2):
                    if {x, y} != {u, v} and rng.random() < p: add(x, y)
                ok = True
                for x in range(n):
                    cand = [y for y in range(n) if y != x and y not in adj[x] and {x, y} != {u, v}]
                    rng.shuffle(cand)
                    while 2 * len(adj[x]) < n:
                        if not cand: ok = False; break
                        add(x, cand.pop())
                    if not ok: break
                if not ok: stats['retries'] += 1; continue
                ex = exits_given(adj, P, m); ex2 = exits_given(adj, P2, e2)
                assert cc1 in ex and cc2 in ex2
                E1, E2 = ex[cc1], ex2[cc2]
                # recompute class and shape from the positions
                marks = {m, j}
                if 0 < cc1 < n: marks.add(cc1)
                if 0 < cc2 < j: marks.add(j - cc2)
                elif j < cc2 < n: marks.add(cc2)
                bs = sorted(marks); kk = len(bs) + 1
                assert bs == b[1:-1], (cls, st, bs, b)
                assert w is not None, ('shape rejected by build but realisable', cls, st)
                ms = match_models(w, adj, E1, E2)
                assert ms, ('world not satisfied', cls, st)
                tr = store.get(st) or next(t_ for t_ in store.values() if t_[1] == w)
                assert tr[1] == w
                s = {'go': 0, 'goal': 0}
                replay(tr, ms[0], E1, E2, s)
                stats['go'] += s['go']; stats['goal'] += s['goal']; stats['instances'] += 1; done += 1
            if forced_bad:
                assert w is None, ('shape accepted by build but the definitions force u~v or a loop', cls, st)
                stats['impossible'] += 1
            elif done < per:
                # no graph with min degree >= n/2 realises the shape: only possible when n is forced to be 3
                # (u needs n/2 neighbours among the n-2 vertices other than v)
                assert all(s_ in ('X', 'F', 'L') for s_ in st) and len(st) == 3, ('could not build instances', cls, st)
                stats['vacuous(n=3)'] = stats.get('vacuous(n=3)', 0) + 1
            else:
                stats['shapes'] += 1; worlds.add(w)
    print(stats, 'distinct worlds exercised:', len(worlds))

if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 3, int(sys.argv[2]) if len(sys.argv) > 2 else 1)
