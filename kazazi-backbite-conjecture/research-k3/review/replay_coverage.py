#!/usr/bin/env python3
"""Which Theorem-A classes / sub-cases and which graphs the kl-mode replays of replay_check.py reach
(same generators and seeds, no proving): classes hit, refined sub-cases hit, share of Ore graphs that are not Dirac."""
import sys, random, collections
sys.path.insert(0, '.')
import thmA_check as TA
from replay_check import random_graph, is_dirac, is_ore, kl_instances
plain, refined = TA.parse_table(TA.TABLE)
for cls_ in ('dirac', 'ore'):
    cond = is_ore if cls_ == 'ore' else is_dirac
    hit = collections.Counter(); nd = 0; G = 0
    for seed in (11, 12, 13):
        rng = random.Random(seed)
        for gi in range(3000):
            n = rng.randint(5, 10); adj = random_graph(n, rng, cond); G += 1
            nd += not is_dirac(n, adj)
            for (P, m, j, c1, c2, C) in kl_instances(adj, n, rng, 12):
                cl, pieces, lens = TA.classify(n, m, j, c1, c2)
                tag = 'plain' if cl in plain else ('one' if lens[cl[2]] == 1 else 'more')
                hit[(cl, tag)] += 1
    print(cls_, 'graphs', G, 'not Dirac', nd, '| chains (class, sub-case) reached: %d of 88' % len(hit),
          '| classes reached: %d of 84' % len({c for c, _ in hit}))
