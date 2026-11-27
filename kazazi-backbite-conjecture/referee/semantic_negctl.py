"""Negative control for semantic_test.py: models are built WITHOUT the degree
condition (only the required edges of the world plus a few random ones).  Then
Lemma 1 can fail, and (S1) 'some generated child is satisfied' must fail in
some samples -- showing that the semantic test can detect a non-exhaustive split."""
import json, os, random, sys
import checker as C, semantic_test as S
rng = random.Random(5)
files = sorted(f for f in os.listdir('certs_json') if f.endswith('.json'))
tot = fail = 0
while tot < 400:
    data = json.load(open(os.path.join('certs_json', rng.choice(files))))
    nodes = data['nodes']
    gos = [i for i, nd in enumerate(nodes) if nd['t'] == 'go']
    if not gos: continue
    for _ in range(20):
        nd = nodes[rng.choice(gos)]
        w = C.load_world(nd['w'])
        # model without degree completion
        runs = []; n = 0
        for k in w.kinds:
            ln = 1 if k == 'v' else rng.randint(1, 4)
            runs.append(list(range(n, n + ln))); n += ln
        X = S.conc(w.X, runs); Xp = S.conc(w.Xp, runs)
        adj = [set() for _ in range(n)]
        for seq in (X, Xp):
            for a, b in zip(seq, seq[1:]): adj[a].add(b); adj[b].add(a)
        for a, b in w.E: adj[runs[a][0]].add(runs[b][0]); adj[runs[b][0]].add(runs[a][0])
        if any(runs[b][0] in adj[runs[a][0]] for a, b in w.NE): continue
        Y = C.norm_arr([tuple(x) for x in nd['Y']], w.kinds)
        kids = [Lg.canon() for _, Lg in C.my_children(w, Y, nd['c'], nd['c2'])]
        ok = any((not m.contradictory()) and S.is_model(m, adj, X, Xp) for m in kids)
        tot += 1; fail += (not ok)
print('negative control (no degree condition): %d samples, %d with NO child satisfied' % (tot, fail))
