#!/usr/bin/env python3
"""ORE MODE (Lemma 1 only for non-adjacent c != c'; certificates in certs_ore/).
Proves every shape variant of every lemma class, exports the proof trees (certs_ore/class_XX.pkl.gz) and
checks them:  (1) split_check at every (GO) node (exhaustiveness of the case split, on concrete skeletons),
              (2) replay of the whole tree on random concrete graphs with min degree >= n/2.
usage: prove_all.py MOD RES [nskel] [nmodels]"""
import sys, time, random, pickle, gzip
from gen_lemmas import classes, variants, build, Impossible
from prover2 import Prover2
from cert import export, tree_stats, check_tree, replay_random, ReplayError
LADDER = [(2, 6), (2, 40), (3, 14)]
import prover
prover.NORMALIZE = True
def prove(w):
    for (d, mu) in LADDER:
        P = Prover2(maxunres=mu, ore=True)
        for dd in range(d + 1):
            if P.prove(w, dd): return P, dd, mu
    return None, None, None
if __name__ == '__main__':
    mod = int(sys.argv[1]); res = int(sys.argv[2])
    nskel = int(sys.argv[3]) if len(sys.argv) > 3 else 40
    nmod = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    cl = classes(); rng = random.Random(12345 + res)
    for ci, cls in enumerate(cl):
        if ci % mod != res: continue
        import os
        if os.path.exists('certs_ore/class_%02d.pkl.gz' % ci): continue
        t0 = time.time(); store = {}; seen = set(); dh = {}; open_ = 0
        tot = {'splits': 0, 'witnesses': 0, 'goal': 0, 'go': 0, 'models': 0, 'nodes': 0}
        for st in variants(cls):
            try: w = build(*cls, st)
            except Impossible: continue
            if w in seen: continue
            seen.add(w)
            P, d, mu = prove(w)
            if P is None:
                open_ += 1; print('OPEN class %d %s %s' % (ci, cls, st)); continue
            t = export(P, w)
            nn, dd = tree_stats(t); assert dd == d
            dh[d] = dh.get(d, 0) + 1; tot['nodes'] += nn
            s1 = check_tree(t, rng, lengths=(1, 2, 3, 4, 5, 6), maxskel=nskel)
            s2 = replay_random(t, rng, trials=nmod, maxseg=4)
            for k_ in s1: tot[k_] += s1[k_]
            for k_ in s2: tot[k_] += s2[k_]
            store[st] = t
        with gzip.open('certs_ore/class_%02d.pkl.gz' % ci, 'wb') as f: pickle.dump((cls, store), f)
        print('class %d %s: variants=%d open=%d depths=%s tree-nodes=%d | split-checks: %d splits, %d witnesses | replays: %d models, %d GO nodes, %d goal leaves | %.0fs' % (
            ci, cls, len(store), open_, dict(sorted(dh.items())), tot['nodes'], tot['splits'], tot['witnesses'], tot['models'], tot['go'], tot['goal'], time.time() - t0))
        sys.stdout.flush()
