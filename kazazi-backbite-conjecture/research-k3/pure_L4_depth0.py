#!/usr/bin/env python3
"""How many pure (L4) worlds close by (L3)-chains without any split (data point for the hierarchy)."""
import collections
from pure import pure_worlds
from arr import component_test
pw = pure_worlds(4)
h = collections.Counter()
for cw, (w, seq, sh) in pw.items():
    h[component_test(w, 3)[0]] += 1
print('pure L4 worlds:', len(pw), ' least k with X ~ X\' in R_k (no split):', dict(h))
