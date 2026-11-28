#!/usr/bin/env python3
"""For every root world and every certificate node: least k such that X ~ X' in R_k(W) (no split)."""
import sys, collections
from common import all_classes, tree_nodes, depth, pattern
from arr import component_test
ore = '--ore' in sys.argv
roots = collections.Counter(); nodes = collections.Counter(); nv = collections.Counter()
bydepth = collections.defaultdict(collections.Counter)
seen = set()
for ci, cls, store in all_classes(ore):
    for st, t in store.items():
        k, n = component_test(t[1], 4)
        roots[k] += 1; bydepth[depth(t)][k] += 1; nv[n] += 0
        for x in tree_nodes(t):
            if id(x) in seen or x[0] != 'go': continue
            seen.add(id(x))
            nodes[component_test(x[1], 3)[0]] += 1
print('roots: least k with X~X\' in R_k (no split):', dict(roots))
for d in sorted(bydepth): print('   roots whose certificate has depth %d:' % d, dict(bydepth[d]))
print('split nodes: least k (no split):', dict(nodes))
