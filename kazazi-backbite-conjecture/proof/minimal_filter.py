#!/usr/bin/env python3
"""stdin: graph6; stdout: those with min degree >= n/2 that are edge-minimal with this property (every edge has an end of degree ceil(n/2))"""
import sys
from exhaustive_small import read_g6
for line in sys.stdin:
    n, adj = read_g6(line); d = (n + 1) // 2
    if any(len(a) < d for a in adj): continue
    if all(len(adj[x]) == d or len(adj[y]) == d for x in range(n) for y in adj[x]): sys.stdout.write(line)
